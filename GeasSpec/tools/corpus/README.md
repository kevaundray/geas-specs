Quirk corpus for `GeasSpec/tools/difftest.py tree <geas> GeasSpec/tools/corpus` (every `.eas`
file is assembled as a main file with the corpus directory as working directory, Go with
`-no-stackcheck`).

Stack-checker reproducers (`internal/stackcheck`). The spec (`Geas.Spec.Assembles`) describes
`-no-stackcheck`; the default CLI additionally needs the stack checker to terminate
(`Geas.Spec.AssemblesCLI`, assumption `StackcheckOK`), which fails here:

| case | `geas -a -no-stackcheck main.eas` | `geas -a main.eas` (default) |
|---|---|---|
| `stackhang_critic/` (found by spec review) | `335b505f60015700`, exit 0 | hangs (`check.go:233-241`) |
| `stackhang_include/` (found by fuzzing) | `60015b600257`, exit 0 | hangs |
| `stackhang_macro/` (never-called macro) | empty output, exit 0 | hangs |
| `stackpanic_include/` | `6003575b`, exit 0 | panic, exit 2 (`check.go:810`, makeslice) |
| `stackpanic_macro/` | `6003575b`, exit 0 | panic, exit 2 |

Checked with geas v0.3.3 (https://github.com/fjl/geas, tag `v0.3.3`), `timeout 5` for the hangs.
