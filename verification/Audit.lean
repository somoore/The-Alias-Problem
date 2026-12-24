import Lean
import Alias
import HopGrants
import Sweep
import Replay
import Completeness
import Fractions
import DyadicComplete
import Optimum
import Receipt
import ReplayAdaptive
import SweepEvents
import SweepOptimal
import SweepPlan
import SweepResult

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

example (c u : Bool) :
    NPComplete Selection.Fractions.encInput (Selection.Fractions.thresholdProblem c u) :=
  Selection.Fractions.threshold_npComplete c u

example {A : Type} [Fintype A] (hn : 1 < Fintype.card A) (b : Nat) :
    ((∃ f : (A × A) × Bool → Fin b → Bool, Alias.Identifies Alias.caller Alias.roster f) ↔
      1 ≤ b) ∧
    ((∃ f : (A × A) × Bool → Fin b → Bool, Alias.Identifies Alias.caller Alias.drift f) ↔
      Nat.clog 2 (Fintype.card A) ≤ b) := Alias.receipt_bits hn b

#check Replay.Study.additive_minimax
#check Sweep.Events.Scan.best
#check Sweep.Events.Scan.cost
#check Sweep.Events.selection
#check Sweep.Events.scan_optimal
#check Sweep.Events.endpoint_iff

open Sweep.Events in
example {n : ℕ} (c : Fin n → Costs) (H : ℝ) (p a : ℕ) (hp : p ≤ n) :
    let w := curves c H
    let t := solveAt w p a (batches w)
    let sel := heaped_top w p t
    let attack := heaped_attack c (mode c t) sel a
    sel.card = p ∧ allowed c a attack ∧ optimal c a sel t (cost c (mode c t) sel attack) :=
  heap_selection c H p a hp

open Sweep.Events in
example {n : ℕ} (w : Fin n → Curve) (p : ℕ) (hp : p ≤ n) :
    let r := compute w p (batches w)
    Budget.work n r.pushes r.pops (ticks (batches w)) r.entrants.length r.log.length ≤
      110*(n+1)*(Nat.log 2 (n+1)+1) ∧ Budget.space n r.pushes ≤ 10*n+1 :=
  (heap_bounds w p hp).2.2.2.2.2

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
