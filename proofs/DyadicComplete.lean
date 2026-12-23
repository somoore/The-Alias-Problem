import DyadicDecision
import DyadicTime
import NearProof
import Membership

namespace Near
open Selection Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-- All costs, deviations and the threshold share a power-of-two denominator.
    The reciprocal charges are allowed to be arbitrary positive rationals. -/
def problem (c : Bool) : Set Data := {a |
  continuous c true a ∧ (∃ e : Nat, a.costDen = 2 ^ e) ∧ 0 < a.p ∧ 0 < threshold a ∧
  ∀ i ∈ a.rows, (i.fixed : ℝ) / a.costDen = (a.p : ℝ) + 1 ∧
    0 < (i.nominal : ℝ) / a.costDen ∧
    |(i.nominal : ℝ) / a.costDen - 1| < 1 / (2 : ℝ) ^ a.rows.length ∧
    |deviation a.costDen i - (a.p : ℝ)| < 1 / (2 : ℝ) ^ a.rows.length}

theorem problem_iff (c : Bool) (a : Data) :
    a ∈ problem c ↔ accepts c true a ∧ restriction a := by
  rw [problem, Set.mem_ofPred_eq, continuous_iff, and_congr_right_iff]
  intro accepted
  have hd : (0 : ℝ) < a.costDen := Nat.cast_pos.mpr accepted.1.2.2.2.1
  simp only [restriction, power_iff, threshold, accepted.2.1, Bool.false_eq_true,
    ite_false, div_pos_iff_of_pos_right hd, Nat.cast_pos, near_real accepted.1]

theorem correct (c : Bool) (x : SubsetSumInstance) :
    x ∈ SubsetSum ↔ (source x.numbers x.target).data c ∈ problem c := by
  let I := source x.numbers x.target
  rw [mem_SubsetSum_iff_sublist, ← source_iff, problem_iff]
  rw [← Input.decision_iff I c]
  exact ⟨fun h => ⟨⟨I.well_data c, rfl, fun _ => rfl, h⟩, restricted_data I c⟩,
    fun h => h.1.2.2.2⟩

theorem mem_np (c : Bool) : problem c ∈ NP encData := by
  have check := bool_and' (test_time.comp (fst encData encBits)) (verifier_time c true)
  refine mem_NP_of_check (p := 2 * Polynomial.X) Decoder.bits check ?_ ?_
  · intro a w ok
    obtain ⟨res, cert⟩ := Bool.and_eq_true_iff.mp ok
    exact (problem_iff c a).mpr ⟨verifier_sound _ _ cert, (test_iff a).mp res⟩
  · intro a member
    obtain ⟨solved, res⟩ := (problem_iff c a).mp member
    obtain ⟨w, ok, len⟩ := verifier_complete solved
    refine ⟨w, Bool.and_eq_true_iff.mpr ⟨(test_iff a).mpr res, ok⟩, ?_⟩
    change w.length ≤ _
    rw [len, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    exact Nat.mul_le_mul_left _ (rows_length_le a)

/-- Both decision problems remain NP-complete under the dyadic restrictions. -/
theorem np_complete (c : Bool) : NPComplete encData (problem c) :=
  ⟨mem_np c, SubsetSum_npHard.trans ⟨_, reduction_time c, correct c⟩⟩

end Near

#print axioms Near.np_complete
