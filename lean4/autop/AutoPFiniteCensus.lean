import AutoPFiniteCore
import Lean

/- Test transport only. Parsing/JSON rendering are outside the formal core
   proof and are exercised by the Rust conformance gate. -/
namespace AutoPFinite.Wire
open Lean
abbrev Decode := Except String

def array (j : Json) : Decode (List Json) := (·.toList) <$> j.getArr?
def scalar (j : Json) : Decode Scalar := do
  match ← array j with
  | [.str "bool"] => pure .bool
  | [.str "nat"] => pure .nat
  | [.str "bits"] => pure .bits
  | [.str "mask"] => pure .mask
  | [.str "id", .str name] => pure (.id name)
  | [.str "enum", .str name, members] =>
    let ms ← (← array members).mapM Json.getStr?
    if ms.isEmpty || ms.length > 32 || ms.eraseDups.length != ms.length then throw "enum heading"
    pure (.enum name ms)
  | _ => throw "scalar type"

def rowType (j : Json) : Decode RowType := do
  let entity ← j.getObjVal? "entity"
  let entity ← if entity == .null then pure none else some <$> entity.getStr?
  let fields ← array (← j.getObjVal? "fields")
  if fields.length > 16 then throw "field limit"
  let fields ← fields.mapM fun f => do
    match ← array f with
    | [.str n, s] => pure (n, ← scalar s)
    | _ => throw "field heading"
  if (fields.map Prod.fst).eraseDups.length != fields.length then throw "duplicate field"
  pure ⟨entity, fields⟩

def primitive (j : Json) : Decode Prim := do
  match ← array j with
  | [.str "record", r] => .record <$> rowType r
  | [.str "set", r] => .set <$> rowType r
  | [.str "field", i] => .field <$> i.getNat?
  | [.str "add"] => pure .add
  | [.str "sub"] => pure .sub
  | [.str "mul"] => pure .mul
  | [.str "eq"] => pure .eq
  | [.str "ne"] => pure .ne
  | [.str "lt"] => pure .lt
  | [.str "le"] => pure .le
  | [.str "gt"] => pure .gt
  | [.str "ge"] => pure .ge
  | [.str "not"] => pure .not
  | [.str "cast", s] => .cast <$> scalar s
  | [.str "union"] => pure .union
  | [.str "count"] => pure .count
  | [.str "some"] => pure .some
  | [.str "none", r] => .none <$> rowType r
  | [.str "is_some"] => pure .isSome
  | [.str "unwrap"] => pure .unwrap
  | [.str "allows"] => pure .allows
  | [.str "key", keys] => .key <$> ((← array keys).mapM Json.getNat?)
  | _ => throw "primitive"

def expression : Nat → Json → Decode Raw
  | 0, _ => .error "wire depth"
  | f+1, j => do
    let sub := expression f
    match ← array j with
    | [.str "lit", s, n] => pure (.lit (← scalar s) (← n.getNat?))
    | [.str "var", i] => .var <$> i.getNat?
    | [.str "app", p, args] => pure (.app (← primitive p) (← (← array args).mapM sub))
    | [.str "if", c, a, b] => pure (.ite (← sub c) (← sub a) (← sub b))
    | [.str "and", a, b] => pure (.and (← sub a) (← sub b))
    | [.str "or", a, b] => pure (.or (← sub a) (← sub b))
    | [.str "bind", a, b] => pure (.bind (← sub a) (← sub b))
    | [.str "query", s, p, v] => pure (.query (← sub s) (← sub p) (← sub v))
    | [.str "join", l, r, p, v] => pure (.join (← sub l) (← sub r) (← sub p) (← sub v))
    | [.str "sum", s, k] => pure (.sum (← sub s) (← sub k))
    | [.str "minimum", s, keys] => pure (.minimum (← sub s) (← (← array keys).mapM sub))
    | _ => throw "expression"

def scalarValue : Scalar → Nat → Json
  | .bool, n => .bool (n == 1)
  | .enum _ ms, n => toJson (ms[n]?.getD "invalid")
  | _, n => toJson n

def rowValue (r : RowType) (ns : List Nat) : Json :=
  Json.mkObj ((r.fields.zip ns).map fun ((name, s), n) => (name, scalarValue s n))

def value : Ty → Data → Json
  | .scalar s, .scalar n => scalarValue s n
  | .row r, .row ns => rowValue r ns
  | .rel r, .rel rs => .arr ((rs.map (rowValue r)).toArray)
  | .option r, .option (some ns) => Json.mkObj [("some", rowValue r ns)]
  | .option _, .option none => Json.mkObj [("none", .bool true)]
  | _, _ => .null

def cell (s : Scalar) (j : Json) : Decode (Cell s) := do
  let n ← j.getNat?
  if h : n < s.bound then pure ⟨n, h⟩ else throw "scalar range"
def board (j : Json) : Decode Boundary.Board := do
  pure ⟨← cell .nat (← j.getObjVal? "id"), ← cell .nat (← j.getObjVal? "version"),
    ← cell .bits (← j.getObjVal? "outer"), ← cell .mask (← j.getObjVal? "editable")⟩

def boardValue (b : Boundary.Board) : Json := Json.mkObj
  [("id", toJson b.id.val), ("version", toJson b.version.val),
   ("outer", toJson b.outer.val), ("editable", toJson b.editable.val)]
def offer (j : Json) : Decode Boundary.Offer := do
  match ← array j with
  | [b, i, p] =>
    let i ← i.getNat?
    if h : i < 4 then pure ⟨← cell .nat b, ⟨i, h⟩, ← cell .nat p⟩ else throw "instrument range"
  | _ => throw "offer"
def request (j : Json) : Decode Boundary.Request := do
  pure ⟨← board (← j.getObjVal? "board"), ← (← array (← j.getObjVal? "offers")).mapM offer,
    ← cell .nat (← j.getObjVal? "budget")⟩
def context (j : Json) : Decode Boundary.Context := do
  pure ⟨← j.getObjValAs? String "profile", ← j.getObjValAs? String "contract",
    ← j.getObjValAs? String "source", ← j.getObjValAs? String "input", ← j.getObjValAs? String "entry",
    ← cell .nat (← j.getObjVal? "request"), ← request (← j.getObjVal? "public")⟩
def reading (j : Json) : Decode Boundary.Reading := do
  pure ⟨← context (← j.getObjVal? "context"), ← offer (← j.getObjVal? "offer"), ← j.getObjValAs? Bool "value"⟩

def response (j : Json) : Decode Json := do
  match j.getObjValAs? String "mode" with
  | .ok "prepare" =>
    let r ← request j
    match Boundary.prepare r.board r.offers r.budget with
    | .error _ => pure (Json.mkObj [("status", toJson "refused")])
    | .ok p => pure (Json.mkObj [("status", toJson "ok"), ("offers", toJson (p.offers.map fun o => [o.board.val, o.instrument.val, o.price.val])),
      ("budget", toJson p.budget.val), ("board", boardValue p.board)])
  | .ok "evidence" =>
    let expected ← context (← j.getObjVal? "expected")
    let actual ← context (← j.getObjVal? "actual")
    let issued ← (← array (← j.getObjVal? "issued")).mapM reading
    let r ← reading (← j.getObjVal? "reading")
    pure (Json.mkObj [("status", toJson "ok"), ("accepted", toJson (Boundary.checkEvidence expected actual issued r))])
  | .ok "repair" =>
    let b ← board (← j.getObjVal? "board")
    let hidden ← j.getObjValAs? Bool "hidden"
    let edits := (List.range 32).filter fun i => Boundary.checkFiniteRepair b hidden ⟨i % 32, Nat.mod_lt _ (by decide)⟩
    pure (Json.mkObj [("status", toJson "ok"), ("edits", toJson edits)])
  | .ok _ => throw "unsupported mode"
  | .error _ =>
    let cf ← j.getObjValAs? Nat "check_fuel"
    let ef ← j.getObjValAs? Nat "eval_fuel"
    if cf > 512 || ef > 512 then throw "core fuel limit"
    let e ← expression 128 (← j.getObjVal? "expr")
    match execute cf ef e with
    | .ok (t, v) => pure (Json.mkObj [("status", toJson "ok"), ("value", value t v)])
    | .error .refused => pure (Json.mkObj [("status", toJson "refused")])
    | .error .stopped => pure (Json.mkObj [("status", toJson "stopped")])

/- Bound a line before the JSON parser sees it; count brackets only outside
   strings. This is a test process, not a network/production observation host. -/
def boundedLine (s : String) : Bool := Id.run do
  if s.utf8ByteSize > 1048576 then return false
  let mut quoted := false
  let mut escaped := false
  let mut depth := 0
  for c in s.toList do
    if quoted then
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then quoted := false
    else if c == '"' then quoted := true
    else if c == '[' || c == '{' then
      depth := depth + 1
      if depth > 256 then return false
    else if c == ']' || c == '}' then
      if depth == 0 then return false
      depth := depth - 1
  return !quoted && depth == 0

def line (s : String) : Json :=
  let decoded := if boundedLine s then Json.parse s >>= response else .error "wire limits"
  match decoded with
  | .ok result => result
  | .error _ => Json.mkObj [("status", toJson "refused")]

end AutoPFinite.Wire


def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let s ← input.getLine
    if s.isEmpty then break
    output.putStrLn (AutoPFinite.Wire.line s).compress
