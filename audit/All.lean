import Lean
import MST

/-! Check every project declaration, including private helpers and
generated declarations. Only the small index of headline results uses
the separate human-readable '#print axioms' reports. -/
open Lean
set_option maxHeartbeats 0 in
run_cmd
  let env ← getEnv
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let math := env.header.moduleNames.contains `MSTMath
  let roots : List (System.FilePath × Name) := if math then
    [("../MST", `MST), ("MSTMath", `MSTMath)] else [("MST", `MST)]
  for (where_, root) in roots do
    for entry in ← where_.readDir do
      if entry.path.extension == some "lean" then
        let leaf := entry.path.fileStem.getD ""
        let name := Name.str root leaf
        unless env.header.moduleNames.contains name do
          throwError "Unimported module: {name}"
  let mut n : Nat := 0
  let mut k : Nat := 0
  for mod in env.header.moduleNames, m in env.header.moduleData do
    if mod.getRoot == `MST || mod.getRoot == `MSTMath then
      k := k + 1
      for decl in m.constNames do
        let deps ← collectAxioms decl
        for d in deps do
          unless allowed.contains d do
            throwError "Unapproved dependency in {decl}: {d}"
        n := n + 1
  if n == 0 || k == 0 then throwError "No project declarations found"
  logInfo m!"All dependencies verified: {n} declarations in {k} project modules."
