import GeasSpec.Unicode

/-!
# EVM instruction sets (`internal/evm/ops.go`, `internal/evm/forkdefs.go`,
`internal/evm/instruction_set.go`)

Only the facts that influence assembly are modelled: opcode names, byte codes, whether an op
takes an immediate byte (EIP-8024 `DUPN`/`SWAPN`/`EXCHANGE`), and which ops each fork contains.
Stack effects and the `Term`/`Jump`/`JumpDest` flags feed warnings only (unreachable-code check,
stack checker) and are omitted.
-/

namespace Geas.Spec

/-- An EVM operation (`ops.go:29-42`). -/
structure Op where
  name : String
  code : UInt8
  hasImmediate : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace Ops

/-- All operations (`ops.go:49-446`), in the order of the Go source. -/
def all : List Op := [
  ⟨"STOP", 0x00, false⟩, ⟨"ADD", 0x01, false⟩, ⟨"MUL", 0x02, false⟩, ⟨"SUB", 0x03, false⟩,
  ⟨"DIV", 0x04, false⟩, ⟨"SDIV", 0x05, false⟩, ⟨"MOD", 0x06, false⟩, ⟨"SMOD", 0x07, false⟩,
  ⟨"ADDMOD", 0x08, false⟩, ⟨"MULMOD", 0x09, false⟩, ⟨"EXP", 0x0a, false⟩,
  ⟨"SIGNEXTEND", 0x0b, false⟩,
  ⟨"LT", 0x10, false⟩, ⟨"GT", 0x11, false⟩, ⟨"SLT", 0x12, false⟩, ⟨"SGT", 0x13, false⟩,
  ⟨"EQ", 0x14, false⟩, ⟨"ISZERO", 0x15, false⟩, ⟨"AND", 0x16, false⟩, ⟨"OR", 0x17, false⟩,
  ⟨"XOR", 0x18, false⟩, ⟨"NOT", 0x19, false⟩, ⟨"BYTE", 0x1a, false⟩, ⟨"SHL", 0x1b, false⟩,
  ⟨"SHR", 0x1c, false⟩, ⟨"SAR", 0x1d, false⟩, ⟨"CLZ", 0x1e, false⟩,
  ⟨"KECCAK256", 0x20, false⟩,
  ⟨"ADDRESS", 0x30, false⟩, ⟨"BALANCE", 0x31, false⟩, ⟨"ORIGIN", 0x32, false⟩,
  ⟨"CALLER", 0x33, false⟩, ⟨"CALLVALUE", 0x34, false⟩, ⟨"CALLDATALOAD", 0x35, false⟩,
  ⟨"CALLDATASIZE", 0x36, false⟩, ⟨"CALLDATACOPY", 0x37, false⟩, ⟨"CODESIZE", 0x38, false⟩,
  ⟨"CODECOPY", 0x39, false⟩, ⟨"GASPRICE", 0x3a, false⟩, ⟨"EXTCODESIZE", 0x3b, false⟩,
  ⟨"EXTCODECOPY", 0x3c, false⟩, ⟨"RETURNDATASIZE", 0x3d, false⟩,
  ⟨"RETURNDATACOPY", 0x3e, false⟩, ⟨"EXTCODEHASH", 0x3f, false⟩,
  ⟨"BLOCKHASH", 0x40, false⟩, ⟨"COINBASE", 0x41, false⟩, ⟨"TIMESTAMP", 0x42, false⟩,
  ⟨"NUMBER", 0x43, false⟩, ⟨"DIFFICULTY", 0x44, false⟩, ⟨"RANDOM", 0x44, false⟩,
  ⟨"GASLIMIT", 0x45, false⟩, ⟨"CHAINID", 0x46, false⟩, ⟨"SELFBALANCE", 0x47, false⟩,
  ⟨"BASEFEE", 0x48, false⟩, ⟨"BLOBHASH", 0x49, false⟩, ⟨"BLOBBASEFEE", 0x4a, false⟩,
  ⟨"SLOTNUM", 0x4b, false⟩,
  ⟨"POP", 0x50, false⟩, ⟨"MLOAD", 0x51, false⟩, ⟨"MSTORE", 0x52, false⟩,
  ⟨"MSTORE8", 0x53, false⟩, ⟨"SLOAD", 0x54, false⟩, ⟨"SSTORE", 0x55, false⟩,
  ⟨"JUMP", 0x56, false⟩, ⟨"JUMPI", 0x57, false⟩, ⟨"PC", 0x58, false⟩, ⟨"MSIZE", 0x59, false⟩,
  ⟨"GAS", 0x5a, false⟩, ⟨"JUMPDEST", 0x5b, false⟩, ⟨"TLOAD", 0x5c, false⟩,
  ⟨"TSTORE", 0x5d, false⟩, ⟨"MCOPY", 0x5e, false⟩] ++
  -- PUSH0 .. PUSH32 = 0x5f .. 0x7f
  (List.range 33).map (fun n => ⟨"PUSH" ++ toString n, (0x5f + n).toUInt8, false⟩) ++
  (List.range 16).map (fun n => ⟨"DUP" ++ toString (n + 1), (0x80 + n).toUInt8, false⟩) ++
  (List.range 16).map (fun n => ⟨"SWAP" ++ toString (n + 1), (0x90 + n).toUInt8, false⟩) ++
  (List.range 5).map (fun n => ⟨"LOG" ++ toString n, (0xa0 + n).toUInt8, false⟩) ++ [
  ⟨"CALLTOKEN", 0xd0, false⟩, ⟨"TOKENBALANCE", 0xd1, false⟩, ⟨"CALLTOKENVALUE", 0xd2, false⟩,
  ⟨"CALLTOKENID", 0xd3, false⟩, ⟨"ISCONTRACT", 0xd4, false⟩, ⟨"FREEZE", 0xd5, false⟩,
  ⟨"UNFREEZE", 0xd6, false⟩, ⟨"FREEZEEXPIRETIME", 0xd7, false⟩, ⟨"VOTEWITNESS", 0xd8, false⟩,
  ⟨"WITHDRAWREWARD", 0xd9, false⟩, ⟨"FREEZEBALANCEV2", 0xda, false⟩,
  ⟨"UNFREEZEBALANCEV2", 0xdb, false⟩, ⟨"CANCELALLUNFREEZEV2", 0xdc, false⟩,
  ⟨"WITHDRAWEXPIREUNFREEZE", 0xdd, false⟩, ⟨"DELEGATERESOURCE", 0xde, false⟩,
  ⟨"UNDELEGATERESOURCE", 0xdf, false⟩,
  ⟨"DUPN", 0xe6, true⟩, ⟨"SWAPN", 0xe7, true⟩, ⟨"EXCHANGE", 0xe8, true⟩,
  ⟨"CREATE", 0xf0, false⟩, ⟨"CALL", 0xf1, false⟩, ⟨"CALLCODE", 0xf2, false⟩,
  ⟨"RETURN", 0xf3, false⟩, ⟨"DELEGATECALL", 0xf4, false⟩, ⟨"CREATE2", 0xf5, false⟩,
  ⟨"STATICCALL", 0xfa, false⟩, ⟨"REVERT", 0xfd, false⟩, ⟨"SELFDESTRUCT", 0xff, false⟩,
  ⟨"SENDALL", 0xff, false⟩]

/-- Names of ops in a contiguous family `PREFIXlo .. PREFIXhi`. -/
def family (pre : String) (lo hi : Nat) : List String :=
  (List.range (hi + 1 - lo)).map fun i => pre ++ toString (lo + i)

end Ops

/-- The forks known to geas (`forkdefs.go:5-290`). -/
inductive Fork where
  | frontier | homestead | tangerinewhistle | spuriousdragon | byzantium | petersburg
  | constantinople | istanbul | berlin | london | paris | shanghai | cancun | prague | osaka
  | amsterdam | tron
  deriving DecidableEq, Repr, Inhabited

namespace Fork

/-- All forks. -/
def all : List Fork :=
  [frontier, homestead, tangerinewhistle, spuriousdragon, byzantium, petersburg, constantinople,
   istanbul, berlin, london, paris, shanghai, cancun, prague, osaka, amsterdam, tron]

/-- `InstructionSetDef.Names` (canonical name first). -/
def names : Fork → List String
  | frontier => ["frontier"]
  | homestead => ["homestead"]
  | tangerinewhistle => ["tangerinewhistle", "eip150"]
  | spuriousdragon => ["spuriousdragon", "eip158"]
  | byzantium => ["byzantium"]
  | petersburg => ["petersburg"]
  | constantinople => ["constantinople"]
  | istanbul => ["istanbul"]
  | berlin => ["berlin"]
  | london => ["london"]
  | paris => ["paris", "merge"]
  | shanghai => ["shanghai"]
  | cancun => ["cancun"]
  | prague => ["prague"]
  | osaka => ["osaka"]
  | amsterdam => ["amsterdam"]
  | tron => ["tron"]

/-- `InstructionSetDef.Parent`. -/
def parent : Fork → Option Fork
  | frontier => none
  | homestead => some frontier
  | tangerinewhistle => some homestead
  | spuriousdragon => some tangerinewhistle
  | byzantium => some spuriousdragon
  | petersburg => some byzantium
  | constantinople => some petersburg
  | istanbul => some constantinople
  | berlin => some istanbul
  | london => some berlin
  | paris => some london
  | shanghai => some paris
  | cancun => some shanghai
  | prague => some cancun
  | osaka => some prague
  | amsterdam => some osaka
  | tron => some shanghai

/-- `InstructionSetDef.Added` (op names). -/
def added : Fork → List String
  | frontier =>
    ["STOP", "ADD", "MUL", "SUB", "DIV", "SDIV", "MOD", "SMOD", "ADDMOD", "MULMOD", "EXP",
     "SIGNEXTEND", "LT", "GT", "SLT", "SGT", "EQ", "ISZERO", "AND", "XOR", "OR", "NOT", "BYTE",
     "KECCAK256", "ADDRESS", "BALANCE", "ORIGIN", "CALLER", "CALLVALUE", "CALLDATALOAD",
     "CALLDATASIZE", "CALLDATACOPY", "CODESIZE", "CODECOPY", "GASPRICE", "EXTCODESIZE",
     "EXTCODECOPY", "BLOCKHASH", "COINBASE", "TIMESTAMP", "NUMBER", "DIFFICULTY", "GASLIMIT",
     "POP", "MLOAD", "MSTORE", "MSTORE8", "SLOAD", "SSTORE", "JUMP", "JUMPI", "PC", "MSIZE",
     "GAS", "JUMPDEST"] ++ Ops.family "PUSH" 1 32 ++ Ops.family "DUP" 1 16 ++
    Ops.family "SWAP" 1 16 ++ Ops.family "LOG" 0 4 ++
    ["CREATE", "CALL", "CALLCODE", "RETURN", "SELFDESTRUCT"]
  | homestead => ["DELEGATECALL"]
  | byzantium => ["STATICCALL", "RETURNDATASIZE", "RETURNDATACOPY", "REVERT"]
  | constantinople => ["SHL", "SHR", "SAR", "EXTCODEHASH", "CREATE2"]
  | istanbul => ["CHAINID", "SELFBALANCE"]
  | london => ["BASEFEE"]
  | paris => ["RANDOM"]
  | shanghai => ["PUSH0"]
  | cancun => ["BLOBHASH", "BLOBBASEFEE", "TSTORE", "TLOAD", "MCOPY", "SENDALL"]
  | osaka => ["CLZ"]
  | amsterdam => ["DUPN", "SWAPN", "EXCHANGE", "SLOTNUM"]
  | tron =>
    ["CALLTOKEN", "TOKENBALANCE", "CALLTOKENVALUE", "CALLTOKENID", "ISCONTRACT", "FREEZE",
     "UNFREEZE", "FREEZEEXPIRETIME", "VOTEWITNESS", "WITHDRAWREWARD", "FREEZEBALANCEV2",
     "UNFREEZEBALANCEV2", "CANCELALLUNFREEZEV2", "WITHDRAWEXPIREUNFREEZE", "DELEGATERESOURCE",
     "UNDELEGATERESOURCE"]
  | _ => []

/-- `InstructionSetDef.Removed` (op names). -/
def removed : Fork → List String
  | paris => ["DIFFICULTY"]
  | cancun => ["SELFDESTRUCT"]
  | _ => []

/-- `lineage()`: the chain of forks from `frontier` to `f`. -/
def lineage (f : Fork) : List Fork :=
  go f 20 []
where
  go (f : Fork) : Nat → List Fork → List Fork
    | 0, acc => f :: acc
    | n + 1, acc => match f.parent with
      | none => f :: acc
      | some p => go p n (f :: acc)

/-- Names of the ops in the instruction set of `f` (`resolveDefs`, `instruction_set.go:163-196`):
along the lineage, first remove `Removed`, then add `Added`. -/
def opNames (f : Fork) : List String :=
  f.lineage.foldl (fun acc g => (acc.filter fun n => !(g.removed.contains n)) ++ g.added) []

/-- `InstructionSet.OpByName` (`instruction_set.go:90-92`) for an upper-case name. -/
def opByName (f : Fork) (name : Bytes) : Option Op :=
  if (f.opNames.map bs).contains name then Ops.all.find? (fun o => bs o.name == name) else none

/-- `InstructionSet.SupportsPush0`. -/
def supportsPush0 (f : Fork) : Bool := f.opNames.contains "PUSH0"

/-- Canonical name (`InstructionSet.Name`). -/
def name (f : Fork) : Bytes := bs (f.names.headD "")

/-- `FindInstructionSet` (`instruction_set.go:51-76`): `strings.ToLower(name)` must equal one
of the fork's names. -/
def find? (n : Bytes) : Option Fork :=
  match toLowerAscii n with
  | none => none
  | some lower => all.find? fun f => (f.names.map bs).contains lower

/-- `LatestFork` (`forkdefs.go:3`): the default target. -/
def latest : Fork := osaka

end Fork

/-- `evm.IsJump` (`ops.go:456-459`): `JUMP` and `JUMPI` (the only ops with the `Jump` flag). -/
def isJumpName (upper : Bytes) : Bool := upper == bs "JUMP" || upper == bs "JUMPI"

/-- `encodeImmediateSingle` (`ops.go:638-647`): DUPN/SWAPN depth 17..235. -/
def encodeImmediateSingle (depth : Nat) : Res UInt8 :=
  if 17 ≤ depth && depth ≤ 107 then .ok (depth - 17).toUInt8
  else if 108 ≤ depth && depth ≤ 235 then .ok (depth + 20).toUInt8
  else err "stack depth out of range (17-235)"

/-- `encodeImmediatePair` (`ops.go:651-673`): EXCHANGE positions `n < m`. -/
def encodeImmediatePair (n m : Nat) : Res UInt8 :=
  if n < 1 || n > 13 then err "first position out of range (1-13)"
  else if m ≤ n || m > 29 then err "second position out of range"
  else if n + m > 30 then err "invalid positions (n+m > 30)"
  else
    let (q, r) := if m ≤ 16 then (n - 1, m - 1) else (29 - m, n - 1)
    let k := q * 16 + r
    .ok (if k > 79 then k + 48 else k).toUInt8

/-- `Op.EncodeImmediateArgs` (`ops.go:620-635`). -/
def encodeImmediateArgs (op : Op) (args : List Nat) : Res UInt8 :=
  if op.name == "DUPN" || op.name == "SWAPN" then
    match args with
    | [d] => encodeImmediateSingle d
    | _ => err "requires 1 immediate"
  else if op.name == "EXCHANGE" then
    match args with
    | [n, m] => encodeImmediatePair n m
    | _ => err "requires 2 immediates"
  else err "does not support immediates"

end Geas.Spec
