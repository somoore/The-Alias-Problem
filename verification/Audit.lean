import Lean
import Alias
import Sweep
import Replay
import Completeness
import Fractions
import DyadicComplete

/- Keep the public claims attached to the continuous languages and to CSLib's
   own definitions of NP and polynomial-time many-one hardness. -/
open Cslib.Complexity

example : NPComplete Selection.encData {a | Selection.continuous false true a} :=
  Selection.single_npComplete
example : NPComplete Selection.encData {a | Selection.continuous true true a} :=
  Selection.coupled_npComplete
example : NPComplete Selection.encData
    {a | a.k = 1 ∧ 0 < a.p ∧ Selection.continuous true true a} :=
  Selection.fixed_one_npComplete
example (c u : Bool) : NPComplete Selection.Fractions.encInput {a | Selection.Fractions.yes c u a} :=
  Selection.Fractions.np_complete c u
example (c : Bool) : NPComplete Selection.encData (Near.problem c) := Near.np_complete c

open Lean in
run_elab do
  let env ← getEnv
  let allowed := #[``propext, ``Quot.sound, ``Classical.choice]
  for src in ← System.FilePath.readDir "proofs" do
    if src.path.extension != some "lean" then continue
    let mod := Name.mkSimple (src.path.fileStem.getD "")
    let some i := env.header.moduleNames.idxOf? mod
      | throwError "Proof module not imported for audit: {mod}"
    let mut checked := 0
    for decl in env.header.moduleData[i]!.constants do
      if decl.isAxiom then throwError "Project axiom: {decl.name}"
      if decl.isTheorem || decl.isDefinition then
        for ax in ← collectAxioms decl.name do
          unless allowed.contains ax do
            throwError "{decl.name} uses an unapproved axiom: {ax}"
        checked := checked + 1
    if checked == 0 then throwError "Empty audit for {mod}"
    IO.println s!"checked {mod} {checked}"
