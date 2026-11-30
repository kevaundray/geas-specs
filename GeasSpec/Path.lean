import GeasSpec.Unicode

/-!
# File paths and the file system

geas resolves `#include` / `assemble()` file names with Go's `path` package
(`internal/loader/loader.go:213-219`, `ResolveRelative`) and reads files through an `io/fs.FS`
(`os.Root.FS()` in the CLI, `cmd/geas/geas.go:144-153`; `fstest.MapFS` in the tests). Both reject
names that are not `fs.ValidPath` (Go `io/fs/fs.go`, `os/root.go: isValidRootFSPath`).
-/

namespace Geas.Spec

/-- The file system: a finite list of regular files `(path, content)`; paths are Go strings
(raw bytes), the first entry for a path wins. Directories, symlinks and I/O errors are not
modelled: a path either names a readable regular file or reading it fails. -/
abbrev FileSys := List (Bytes × Bytes)

/-- A file system from an association list (the identity; kept for readability). -/
def FileSys.ofList (l : List (Bytes × Bytes)) : FileSys := l

/-- `utf8.ValidString`. -/
def validUtf8 (b : Bytes) : Bool :=
  (decodeChars b).all fun c => !(c.rune == runeError && c.raw.length == 1)

/-- Split at every `/`. -/
def splitSlash (p : Bytes) : List Bytes :=
  p.splitOn (ch '/')

/-- `fs.ValidPath` (Go `io/fs/fs.go`): valid UTF-8, and either `"."` or a non-empty sequence of
`/`-separated elements none of which is empty, `"."` or `".."`. -/
def validPath (p : Bytes) : Bool :=
  validUtf8 p &&
    (p == bs "." || (splitSlash p).all fun e => !(e.isEmpty || e == bs "." || e == bs ".."))

/-- `fs.ReadFile(fsys, name)`. Reading `"."` (the root directory) fails. -/
def readFile (fs : FileSys) (p : Bytes) : Option Bytes :=
  if validPath p && p != bs "." then lookup p fs else none

/-- `path.Clean` (Go `path/path.go`), in its equivalent segment-stack form: drop empty and
`"."` elements, let `".."` cancel the preceding ordinary element (or be dropped at the root of a
rooted path, or be kept when nothing can be cancelled), and render `"."` for an empty result. -/
def cleanPath (p : Bytes) : Bytes :=
  if p.isEmpty then bs "." else
  let rooted := p.head? == some (ch '/')
  let step (st : List Bytes) (e : Bytes) : List Bytes :=
    if e.isEmpty || e == bs "." then st
    else if e == bs ".." then
      match st with
      | top :: rest => if top == bs ".." then (if rooted then st else e :: st) else rest
      | [] => if rooted then [] else [e]
    else e :: st
  let segs := ((splitSlash p).foldl step []).reverse
  let body := (segs.intersperse (bs "/")).flatten
  if rooted then ch '/' :: body
  else if body.isEmpty then bs "." else body

/-- `path.Dir`: everything up to the last `/`, cleaned. -/
def dirPath (p : Bytes) : Bytes :=
  let i := p.length - ((p.reverse.takeWhile (· != ch '/')).length)
  cleanPath (p.take i)

/-- `path.Join(dir, name)` for a non-empty `dir` (always the case here: `path.Dir` never
returns ""): `Clean(dir + "/" + name)`. -/
def joinPath (dir name : Bytes) : Bytes :=
  cleanPath (dir ++ [ch '/'] ++ name)

/-- `loader.ResolveRelative` (`internal/loader/loader.go:213-219`). -/
def resolveRelative (base name : Bytes) : Res Bytes :=
  let res := cleanPath (joinPath (dirPath base) name)
  if res == bs ".." || (bs "../").isPrefixOf res then err "path escapes project root"
  else .ok res

end Geas.Spec
