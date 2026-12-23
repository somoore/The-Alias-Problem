import Bridge
import Continuous
import Membership
import ReductionTime

/- The target is the real-perturbation language on all encoded instances.
   The parameter unitOnly restricts the budget, never the feasible masks.
   Hardness uses the binary SUBSET SUM result in CSLib Frontier. -/
namespace Selection

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def problem (coupled unitOnly : Bool) : Set Data := {a | continuous coupled unitOnly a}

theorem continuous_mem_np (coupled unitOnly : Bool) :
    problem coupled unitOnly ∈ NP encData := by
  have eq : problem coupled unitOnly = {a | accepts coupled unitOnly a} :=
    Set.ext fun a => continuous_iff coupled unitOnly a
  rw [eq]
  exact mem_np coupled unitOnly

theorem reduction_correct (coupled unitOnly : Bool) (x : SubsetSumInstance) :
    x ∈ SubsetSum ↔ transform coupled x.numbers x.target ∈ problem coupled unitOnly :=
  mem_SubsetSum_iff_sublist.trans ((continuous_iff coupled unitOnly _).trans
    (transform_iff coupled unitOnly x.numbers x.target)).symm

theorem subset_sum_reduces (coupled unitOnly : Bool) :
    PolyTimeReducible encSubsetSum encData SubsetSum (problem coupled unitOnly) :=
  ⟨_, reduction_time coupled, reduction_correct coupled unitOnly⟩

/-- With unitOnly = false Γ is part of the input. With true it must equal one. -/
theorem complete (coupled unitOnly : Bool) : NPComplete encData (problem coupled unitOnly) :=
  ⟨continuous_mem_np coupled unitOnly, SubsetSum_npHard.trans (subset_sum_reduces coupled unitOnly)⟩

/-- W-Con-Car(p) at unit budget. -/
theorem single_npComplete : NPComplete encData (problem false true) := complete false true

/-- W-Con-Car(p,k) at unit budget. -/
theorem coupled_npComplete : NPComplete encData (problem true true) := complete true true

/-- Even the restriction to positive p and a prescribed k has this classification
    for k = 0 in the single encoding and k = 1 in the coupled encoding. -/
def restricted (c : Bool) : Set Data :=
  {a | a.k = (if c then 1 else 0) ∧ 0 < a.p ∧ a ∈ problem c true}

theorem restricted_npComplete (c : Bool) : NPComplete encData (restricted c) := by
  constructor
  · let check := fun w : Data × List Bool =>
      (decide (w.1.k = if c then 1 else 0) && decide (0 < w.1.p)) && verifier c true w
    have h : ComputableInPolyTime check (encProd encData encBits) encBool := by
      have ha := fst encData encBits
      exact bool_and' (bool_and' (decide_eq' (encData_k_polyTime ha) (const _))
        (binary_lt' (const 0) (encData_p_polyTime ha))) (verifier_time c true)
    refine mem_NP_of_check (p := 2 * Polynomial.X) Decoder.bits h ?_ ?_
    · intro a w hw
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact ⟨hw.1.1, hw.1.2, (continuous_iff c true a).mpr (verifier_sound _ _ hw.2)⟩
    · rintro a ⟨hk, hp, ok⟩
      obtain ⟨w, accept, len⟩ := verifier_complete ((continuous_iff c true a).mp ok)
      refine ⟨w, by simp [check, hk, hp, accept], ?_⟩
      change w.length ≤ _
      rw [len, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      exact Nat.mul_le_mul_left _ (rows_length_le a)
  · refine SubsetSum_npHard.trans ⟨_, reduction_time c, ?_⟩
    intro x
    rw [reduction_correct c true]
    refine ⟨fun h => ⟨?_, ?_, h⟩, fun h => h.2.2⟩
    · simp only [transform]
      split <;> rfl
    · simp only [transform]
      split <;> exact Nat.succ_pos _

theorem fixed_one_npComplete : NPComplete encData (restricted true) :=
  restricted_npComplete true

end Selection

#print axioms Selection.single_npComplete
#print axioms Selection.coupled_npComplete
#print axioms Selection.fixed_one_npComplete
