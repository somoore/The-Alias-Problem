import Fractions
import Completeness
import Mathlib.Data.Finset.Max

/- The source paper minimizes a worst-case cost. This file relates that
   optimum to the decision language, including ties at the threshold. -/
namespace Selection
open Cslib.Complexity

/-- A feasible plan has worst cost v, and every feasible plan admits
    a perturbation whose cost is at least v. -/
def minimumCost (c : Bool) (a : Data) (v : ℝ) : Prop :=
  (∃ x y δ, feasible c a x y ∧ allowed a δ ∧ objective a x y δ = v ∧
    ∀ δ', allowed a δ' → objective a x y δ' ≤ v) ∧
  ∀ x y, feasible c a x y → ∃ δ, allowed a δ ∧ v ≤ objective a x y δ

private theorem masks_exist (rs : List Row) (p : Nat) (le : p ≤ rs.length) :
    ∃ x y : List Bool, x.length = rs.length ∧ y.length = rs.length ∧
    (pick rs x).length = 0 ∧ (pick rs y).length = p ∧ both x y = 0 ∧ both y y = p := by
  induction rs generalizing p with
  | nil =>
    have : p = 0 := by simpa using le
    subst p
    exact ⟨[], [], rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons r rs ih =>
    cases p with
    | zero =>
      obtain ⟨x,y,lx,ly,px,py,b,d⟩ := ih 0 (Nat.zero_le _)
      exact ⟨false::x, false::y, congrArg Nat.succ lx, congrArg Nat.succ ly, px, py, b, d⟩
    | succ p =>
      obtain ⟨x,y,lx,ly,px,py,b,d⟩ := ih p (Nat.le_of_succ_le_succ le)
      exact ⟨false::x, true::y, congrArg Nat.succ lx, congrArg Nat.succ ly, px,
        congrArg Nat.succ py, b, congrArg Nat.succ d⟩

private def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

private theorem included (x : List Bool) : x ∈ words x.length := by
  induction x with
  | nil => simp [words]
  | cons b x ih => cases b <;> simp [words, ih]

/-- Both extrema exist for every valid input. The finite enumeration in
    this existence proof is separate from the polynomial verifier. -/
theorem minimum_exists (c : Bool) {a : Data} (ok : well a) :
    ∃ v, minimumCost c a v := by
  classical
  let all := (words a.rows.length).toFinset
  let plans := (all ×ˢ all).filter (fun p => feasible c a p.1 p.2)
  have mem (x y) (h : feasible c a x y) : (x,y) ∈ plans := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨List.mem_toFinset.mpr (h.1 ▸ included x : x ∈ words a.rows.length),
       List.mem_toFinset.mpr (h.2.1 ▸ included y : y ∈ words a.rows.length)⟩, h⟩
  have nonempty : plans.Nonempty := by
    obtain ⟨x,y,lx,ly,px,py,b,d⟩ := masks_exist a.rows a.p ok.2.1
    cases c
    · exact ⟨(x,y), mem x y ⟨lx,ly,by simp [px,py,b]⟩⟩
    · exact ⟨(y,y), mem y y ⟨ly,ly,by simp [py,d]⟩⟩
  have extremum (p : List Bool × List Bool) (h : p ∈ plans) :=
    attained ok (show feasible c a p.1 p.2 from (Finset.mem_filter.mp h).2)
  let attack (p : List Bool × List Bool) : List ℝ :=
    if h : p ∈ plans then (extremum p h).choose else []
  have spec (p) (h : p ∈ plans) : allowed a (attack p) ∧
      ∀ δ, allowed a δ → objective a p.1 p.2 δ ≤ objective a p.1 p.2 (attack p) := by
    simpa only [attack, dite_eq_left h] using (extremum p h).choose_spec
  obtain ⟨p,hp,least⟩ := plans.exists_min_image
    (fun p => objective a p.1 p.2 (attack p)) nonempty
  exact ⟨objective a p.1 p.2 (attack p), ⟨p.1, p.2, attack p, (Finset.mem_filter.mp hp).2,
    (spec p hp).1, rfl, (spec p hp).2⟩, fun x y h =>
      ⟨attack (x,y), (spec (x,y) (mem x y h)).1, least (x,y) (mem x y h)⟩⟩

theorem threshold_iff_minimum {c : Bool} {a : Data} {v : ℝ} (h : minimumCost c a v) :
    (∃ x y, feasible c a x y ∧ robust a x y) ↔ v ≤ threshold a := by
  constructor
  · rintro ⟨x,y,plan,pass⟩
    obtain ⟨δ,ok,le⟩ := h.2 x y plan
    exact le.trans (pass δ ok)
  · intro le
    obtain ⟨x,y,_,plan,_,_,bound⟩ := h.1
    exact ⟨x,y,plan,fun δ ok => (bound δ ok).trans le⟩

namespace Fractions

def thresholdProblem (c u : Bool) : Set Input := {i | valid i ∧ (u = true → value i.budget = 1) ∧
  ∃ v, minimumCost c (convert i) v ∧ v ≤ bound i}

theorem threshold_matches (c u : Bool) (i : Input) :
    i ∈ thresholdProblem c u ↔ yes c u i := by
  rw [← convert_iff, continuous, well_iff, thresholdProblem, Set.mem_ofPred_eq]
  refine and_congr_right fun h => ?_
  rw [budget_exact h, ← threshold_exact h]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨v,hv,le⟩
    exact (threshold_iff_minimum hv).mpr le
  · intro pass
    obtain ⟨v,hv⟩ := minimum_exists c ((well_iff i).mpr h)
    exact ⟨v,hv,(threshold_iff_minimum hv).mp pass⟩

theorem threshold_npComplete (c u : Bool) : NPComplete encInput (thresholdProblem c u) := by
  have eq : thresholdProblem c u = {i | yes c u i} := Set.ext (threshold_matches c u)
  rw [eq]
  exact np_complete c u

end Fractions
end Selection
