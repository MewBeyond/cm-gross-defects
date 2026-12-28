import Lean.Replay
import Lean.Util.CollectAxioms

/-! Audit utility. Read the submitted objects as data. Only the external
library imports enter the initial checking environment. -/

open Lean

private def requireOK (v : Bool) (message : String) : IO Unit := do
  if !v then throw (IO.userError message)

private def inProject (n : Name) : Bool :=
  n == `Article || (`Gross).isPrefixOf n

private def inspect (d : ConstantInfo) : IO Unit := do
  match d with
  | .defnInfo val => requireOK (val.safety == .safe) s!"unchecked definition {d.name}"
  | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
  | _ => throw (IO.userError s!"unexpected declaration form for {d.name}")

private def identicalTheorem (x y : ConstantInfo) : Bool :=
  match x,y with
  | .thmInfo u, .thmInfo v =>
    u.levelParams == v.levelParams && u.type.equal v.type && u.value.equal v.value
  | _,_ => false

private def foundations (env : Environment) (names : List Name) : IO Unit := do
  let walk : Lean.CollectAxioms.M Unit := names.forM Lean.CollectAxioms.collect
  let (_, result) := (walk.run env).run {}
  let expected := #[`Classical.choice,`Quot.sound,`propext]
  requireOK (expected.size == result.axioms.size && result.axioms.all expected.contains)
    s!"unexpected foundations {result.axioms}"
  IO.println "Foundation union = [Classical.choice, Quot.sound, propext]"

def main (args : List String) : IO Unit := do
  let dir :: files := args | throw (IO.userError "expected directory and module names")
  initSearchPath (← findSysroot)
  let requested := files.map String.toName
  requireOK (requested.contains `Article && requested.all inProject) "bad module list"
  let mut context : Array Import := #[]
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut batches : Array (Std.HashMap Name ConstantInfo) := #[]
  let mut loaded : NameSet := {}
  let mut theoremCount := 0
  for mod in requested do
    requireOK (!loaded.contains mod) s!"duplicate module {mod}"
    let rel := mod.toString.replace "." "/" ++ ".olean"
    let (data,_) ← readModuleData (System.FilePath.mk dir / rel)
    for dep in data.imports do
      if inProject dep.module then
        requireOK (loaded.contains dep.module) s!"missing earlier import {dep.module}"
      else
        if !context.any (fun k => k.module == dep.module) then context := context.push dep
    loaded := loaded.insert mod
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for d in data.constants do
      inspect d
      if let some other := declarations[d.name]? then
        requireOK (identicalTheorem d other) s!"conflicting declarations {d.name}"
      else
        if let .thmInfo _ := d then theoremCount := theoremCount + 1
        declarations := declarations.insert d.name d
        batch := batch.insert d.name d
    batches := batches.push batch
  let base ← importModules context {} (trustLevel := 0)
  requireOK (!base.header.moduleNames.any inProject) "project present in library"
  for (n,_) in declarations do
    requireOK ((base.toKernelEnv.find? n).isNone) s!"library already defines {n}"
  -- Each source module has its own private namespace. Reuse the entire
  -- checked kernel environment, starting a fresh elaborator name index
  -- for the next module. Generated match lemmas in different modules
  -- may have equal user-facing names but distinct kernel names.
  let mut checked := base
  for batch in batches do
    checked ← (Environment.ofKernelEnv checked.toKernelEnv).replay batch
  let kernel := checked.toKernelEnv
  for (n,source) in declarations do
    let some got := kernel.find? n | throw (IO.userError s!"replay omitted {n}")
    requireOK (got.name == n && got.levelParams == source.levelParams &&
        got.type.equal source.type) s!"replayed type differs at {n}"
    match got, source with
    | .thmInfo v, .thmInfo w =>
      requireOK (v.value.equal w.value) s!"proof differs at {n}"
    | .defnInfo v, .defnInfo w =>
      requireOK (v.value.equal w.value) s!"definition differs at {n}"
    | .inductInfo _, .inductInfo _ | .ctorInfo _, .ctorInfo _ | .recInfo _, .recInfo _ => pure ()
    | _, _ => throw (IO.userError s!"replayed kind differs at {n}")
  foundations checked declarations.keys
  IO.println s!"Replayed {files.length} modules with {declarations.size} distinct declarations."
  IO.println s!"Distinct theorem entries including generated lemmas = {theoremCount}"
