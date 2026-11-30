#!/usr/bin/env python3
"""Differential test of the Lean geas spec (GeasSpec) against Go geas.

Usage (from the repository root, after `lake build GeasSpec.Spec`):
  difftest.py yaml <tests.yaml>...          # geas' own test-suite expectations (CompileString
                                            # with an fstest.MapFS; `globals` cases skipped)
  difftest.py stdin <geas-binary> <dir>...  # `geas -a -` on every *.eas file of <dir> (no fs)
  difftest.py tree <geas-binary> <root>...  # `geas -a <file>` (cwd = <root>) on every *.eas
                                            # file below <root>, all files of <root> as the fs

Go is run with `-no-stackcheck` (the mode `Geas.Spec.Assembles` specifies exactly). Each case
has an expected result: hex bytecode, or "error" when geas exits non-zero. The script emits a
Lean file evaluating `Geas.Spec.assembleSource` / `Geas.Spec.assembleFile` on every case and
reports every mismatch. The spec running out of fuel is a separate outcome ("FUEL"); it always
counts as a failure (no case is expected to need more than FUEL).
"""
import os
import json
import subprocess
import sys
import tempfile

FUEL = 1000000


def lean_bytes(b: bytes) -> str:
    return f'(unhex "{b.hex()}")'


def yaml_cases(paths):
    import yaml
    for path in paths:
        with open(path) as f:
            tests = yaml.safe_load(f)
        for name, t in sorted(tests.items()):
            inp, out = t["input"], t["output"]
            if inp.get("globals"):
                continue  # SetGlobal overrides are library-only, not modelled
            files = {k.encode(): v.encode() for k, v in (inp.get("files") or {}).items()}
            expected = None if out.get("errors") else str(out.get("bytecode", "")).replace(" ", "")
            yield name, None, inp["code"].encode(), files if files else None, expected


def run_geas(geas, args, cwd=None, stdin=None):
    r = subprocess.run([geas, "-a", "-no-nl", "-no-stackcheck", *args], input=stdin, cwd=cwd,
                       capture_output=True, timeout=120)
    return r.stdout.decode().strip() if r.returncode == 0 else None


def stdin_cases(geas, dirs):
    for d in dirs:
        for name in sorted(os.listdir(d)):
            if name.endswith(".eas"):
                with open(os.path.join(d, name), "rb") as f:
                    src = f.read()
                yield name, None, src, None, run_geas(geas, ["-"], stdin=src)


def tree_cases(geas, roots):
    for root in roots:
        files = {}
        for dirpath, _, names in os.walk(root):
            for n in names:
                p = os.path.join(dirpath, n)
                with open(p, "rb") as f:
                    files[os.path.relpath(p, root).encode()] = f.read()
        for rel in sorted(files):
            if rel.endswith(b".eas"):
                yield (os.path.join(root, rel.decode()), rel, b"", files,
                       run_geas(geas, [rel.decode()], cwd=root))


def run(cases):
    lines = ["import GeasSpec.Spec", "open Geas.Spec", "set_option maxRecDepth 100000", "",
             "def hex (b : Bytes) : String := String.join (b.map fun x =>",
             "  let s := Nat.toDigits 16 x.toNat; String.ofList (if s.length = 1 then '0' :: s else s))",
             "def hexVal (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87",
             "def unhex (s : String) : Bytes :=",
             "  let rec go : List Char → Bytes",
             "    | a :: b :: r => (hexVal a * 16 + hexVal b).toUInt8 :: go r",
             "    | _ => []",
             "  go s.toList", ""]
    names = []
    for i, (name, main, src, files, expected) in enumerate(cases):
        fsl = None if files is None else \
            "(FileSys.ofList [" + ",".join(f"({lean_bytes(k)},{lean_bytes(v)})"
                                           for k, v in files.items()) + "])"
        if main is None:
            fs = "none" if fsl is None else f"(some {fsl})"
            call = f"assembleSource {FUEL} {fs} {lean_bytes(src)}"
        else:
            call = f"assembleFile {FUEL} {fsl} {lean_bytes(main)}"
        exp = '"error"' if expected is None else f'"ok:{expected}"'
        lines.append(f"def case{i} : String × String × Res Bytes := "
                     f"({json.dumps(name)}, {exp}, {call})")
        names.append(f"case{i}")
    lines += ["", "def check : IO Unit := do",
              "  let mut bad := 0",
              f"  for (name, exp, res) in [{', '.join(names)}] do",
              "    let got := match res with",
              "      | .ok b => \"ok:\" ++ hex b",
              "      | .error .fuel => \"FUEL\"",
              "      | .error (.error _) => \"error\"",
              "    if got != exp then",
              "      bad := bad + 1",
              "      IO.println s!\"MISMATCH {name}: spec {got} expected {exp}\"",
              f"  IO.println s!\"{len(names)} cases, {{bad}} mismatches\"",
              "", "#eval check"]
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write("\n".join(lines))
        path = f.name
    r = subprocess.run(["lake", "env", "lean", path], capture_output=True, text=True)
    print(r.stdout, r.stderr, sep="")
    os.unlink(path)
    if " 0 mismatches" not in r.stdout:
        sys.exit(1)


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else ""
    if mode == "yaml":
        run(list(yaml_cases(sys.argv[2:])))
    elif mode == "stdin":
        run(list(stdin_cases(sys.argv[2], sys.argv[3:])))
    elif mode == "tree":
        run(list(tree_cases(sys.argv[2], sys.argv[3:])))
    else:
        sys.exit(__doc__)
