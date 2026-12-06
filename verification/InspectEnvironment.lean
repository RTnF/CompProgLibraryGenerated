import Lean

open Lean

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

def namesJson (names : Array Name) : Json :=
  toJson (names.map Name.toString)

def ownerModule (env : Environment) (name : Name) : Name :=
  (env.getModuleIdxFor? name).map
    (fun idx => env.header.moduleNames[idx.toNat]!) |>.getD .anonymous

partial def dumpClosure (env : Environment) (pending : List Name) (seen : NameSet)
    (details : Option (Std.HashSet String)) (statementsOnly : Bool := false) : IO Unit := do
  match pending with
  | [] => pure ()
  | name :: rest =>
    if seen.contains name then dumpClosure env rest seen details statementsOnly
    else
      let some ci := env.find? name | throw (IO.userError s!"missing declaration {name}")
      let typeDeps := ci.type.getUsedConstants
      let body := ci.value? (allowOpaque := true)
      let bodyDeps := if statementsOnly && kind ci == "theorem" then #[]
        else body.map (·.getUsedConstants) |>.getD #[]
      let ctorDeps := match ci with
        | .inductInfo i => i.ctors.toArray
        | _ => #[]
      let owner := ownerModule env name
      let fields := [("name", toJson name.toString), ("internal", toJson name.isInternalOrNum), ("kind", toJson (kind ci)),
        ("module", toJson owner.toString), ("unsafe", toJson ci.isUnsafe),
        ("type_dependencies", namesJson typeDeps),
        ("dependencies", namesJson (typeDeps ++ bodyDeps ++ ctorDeps))]
      let fields := if details.all (·.contains name.toString) then
        fields ++ [("type", toJson (reprStr ci.type)), ("levels", toJson (reprStr ci.levelParams)),
          ("body", toJson (if kind ci == "theorem" then "" else body.map reprStr |>.getD ""))]
        else fields
      IO.println (Json.mkObj fields).compress
      -- depth-first: prepending the new work keeps each step linear (appending to `rest` copied the whole worklist)
      dumpClosure env ((typeDeps ++ bodyDeps ++ ctorDeps).toList ++ rest) (seen.insert name) details statementsOnly

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let module := args.headD "Proofs" |>.toName
  let env ← importModules #[{module}] {} (trustLevel := 0)
  if let "--statement-modules" :: modules := args.drop 1 then
    let owners : NameSet := modules.foldl (fun set owner => set.insert owner.toName) {}
    let roots := env.constants.toList.filterMap fun (name, ci) =>
      if kind ci == "theorem" && (`Proofs).isPrefixOf name && owners.contains (ownerModule env name)
      then some name else none
    return ← dumpClosure env roots {} none (statementsOnly := true)
  let roots := if module == `Init then [`propext, `Classical.choice, `Quot.sound]
    else env.constants.toList.filterMap fun (name, _) =>
      if (`Proofs).isPrefixOf (ownerModule env name) then some name else none
  let (details, extras) ← match args.drop 1 with
    | "--details-from" :: path :: extras => do
      let details ← IO.FS.lines path
      pure (some (details.foldl (fun set name => set.insert name) ({} : Std.HashSet String)), extras)
    | extras => pure (none, extras)
  dumpClosure env (roots ++ extras.map String.toName) {} details
