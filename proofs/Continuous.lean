import Model
import Mathlib.Basic.Real.Basic

/- The perturbation vector has one real entry per row, including the rows
   outside y. A positive entry pays the full reciprocal charge. -/
namespace Selection

open Prefix

noncomputable def deviation (c : Nat) (i : Row) : ℝ := (i.hit.gain : ℝ) / c

def box (c : Nat) : List Row → List ℝ → Prop :=
  List.Forall₂ (fun i d => 0 ≤ d ∧ d ≤ deviation c i)

noncomputable def spend (c : Nat) (rows : List Row) (δ : List ℝ) : ℝ :=
  (List.zipWith (fun i d => if 0 < d then 1 / deviation c i else 0) rows δ).sum

noncomputable def increase (y : List Bool) (δ : List ℝ) : ℝ :=
  (List.zipWith (fun b d => if b then d else 0) y δ).sum

def allowed (a : Data) (δ : List ℝ) : Prop :=
  box a.costDen a.rows δ ∧ spend a.costDen a.rows δ ≤ (a.cap : ℝ) / a.unitDen

noncomputable def objective (a : Data) (x y : List Bool) (δ : List ℝ) : ℝ :=
  (base a x y : ℝ) / a.costDen + increase y δ

/-- The negative branch encodes negative numerators beginning at −1. -/
noncomputable def threshold (a : Data) : ℝ :=
  if a.negative then -((a.limit : ℝ) + 1) / a.costDen else (a.limit : ℝ) / a.costDen

def robust (a : Data) (x y : List Bool) : Prop :=
  ∀ δ, allowed a δ → objective a x y δ ≤ threshold a

def continuous (coupled unitOnly : Bool) (a : Data) : Prop :=
  well a ∧ (unitOnly = true → (a.cap : ℝ) / a.unitDen = 1) ∧
  ∃ x y : List Bool, feasible coupled a x y ∧ robust a x y

theorem unit_budget_iff {a : Data} (ok : well a) :
    (a.cap : ℝ) / a.unitDen = 1 ↔ a.cap = a.unitDen := by
  have hu : (0 : ℝ) < a.unitDen := Nat.cast_pos.mpr ok.2.2.2.2.1
  rw [div_eq_iff hu.ne', one_mul, Nat.cast_inj]

theorem reciprocal {c u : Nat} {i : Row} (hc : 0 < c) (hu : 0 < u)
    (hi : i.hit.charge * i.hit.gain = u * c) :
    0 < deviation c i ∧ 1 / deviation c i = (i.hit.charge : ℝ) / u := by
  have hg : (0 : ℝ) < i.hit.gain :=
    Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left (hi.symm ▸ Nat.mul_pos hu hc))
  have hru : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  refine ⟨div_pos hg (Nat.cast_pos.mpr hc), ?_⟩
  rw [deviation, one_div, inv_div, div_eq_div_iff hg.ne' hru.ne',
    ← Nat.cast_mul, ← Nat.cast_mul, hi, Nat.mul_comm]

/-- Drop perturbations outside y and raise selected positive entries to
    their upper bounds. Neither operation increases the budget spent. -/
theorem to_support {c u : Nat} {rows : List Row} {δ : List ℝ}
    (hc : 0 < c) (hu : 0 < u)
    (recip : ∀ i ∈ rows, i.hit.charge * i.hit.gain = u * c)
    (bounded : box c rows δ) (y : List Bool) (len : y.length = rows.length) :
    ∃ zs : List Item, zs.Sublist ((pick rows y).map Row.hit) ∧
      (price zs : ℝ) / u ≤ spend c rows δ ∧ increase y δ ≤ (reward zs : ℝ) / c := by
  induction bounded generalizing y with
  | nil =>
    simp only [List.length_nil, List.length_eq_zero_iff] at len
    exact ⟨[], List.nil_sublist _, by simp [price, spend], by simp [len, reward, increase]⟩
  | @cons i d rows δ hd _ ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      have ht : ∀ j ∈ rows, j.hit.charge * j.hit.gain = u * c :=
        fun j hj => recip j (List.mem_cons_of_mem i hj)
      obtain ⟨zs, sub, fit, bound⟩ := ih ht y (by simpa using len)
      obtain ⟨pos, eq⟩ := reciprocal hc hu (recip i (by simp))
      cases b with
      | false =>
        refine ⟨zs, by simpa [pick] using sub, fit.trans ?_, by simpa [increase] using bound⟩
        unfold spend
        rw [List.zipWith_cons_cons, List.sum_cons]
        apply le_add_of_nonneg_left
        split
        · exact (div_pos one_pos pos).le
        · exact le_rfl
      | true =>
        by_cases h : 0 < d
        · refine ⟨i.hit :: zs, by simpa [pick] using sub.cons_cons i.hit, ?_, ?_⟩
          · change ((i.hit.charge + price zs : Nat) : ℝ) / u ≤ _
            rw [Nat.cast_add, add_div, ← eq]
            simpa [spend, h] using add_le_add (le_refl (1 / deviation c i)) fit
          · change _ ≤ ((i.hit.gain + reward zs : Nat) : ℝ) / c
            rw [Nat.cast_add, add_div]
            simpa [increase, deviation] using add_le_add hd.2 bound
        · have hz := le_antisymm (le_of_not_gt h) hd.1
          exact ⟨zs, by simpa [pick] using sub.cons i.hit, by simpa [spend, h] using fit,
            by simpa [increase, hz] using bound⟩

/-- Realize each support by a vector with zeroes off the support.
    Induction on list positions preserves multiplicity even at ties. -/
theorem of_support {c u : Nat} {rows : List Row} {y : List Bool} {zs : List Item}
    (hc : 0 < c) (hu : 0 < u)
    (recip : ∀ i ∈ rows, i.hit.charge * i.hit.gain = u * c)
    (len : y.length = rows.length) (sub : zs.Sublist ((pick rows y).map Row.hit)) :
    ∃ δ, box c rows δ ∧ spend c rows δ = (price zs : ℝ) / u ∧
      increase y δ = (reward zs : ℝ) / c := by
  induction rows generalizing y zs with
  | nil =>
    simp only [List.length_nil, List.length_eq_zero_iff] at len
    simp [len, pick] at sub
    exact ⟨[], .nil, by simp [sub, spend, price], by simp [len, sub, increase, reward]⟩
  | cons i rows ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      have ht : ∀ j ∈ rows, j.hit.charge * j.hit.gain = u * c :=
        fun j hj => recip j (List.mem_cons_of_mem i hj)
      have tail : y.length = rows.length := by simpa using len
      obtain ⟨pos, eq⟩ := reciprocal hc hu (recip i (by simp))
      have skip {ws : List Item} (h : ws.Sublist ((pick rows y).map Row.hit)) :
          ∃ δ, box c (i :: rows) δ ∧ spend c (i :: rows) δ = (price ws : ℝ) / u ∧
            increase (b :: y) δ = (reward ws : ℝ) / c := by
        obtain ⟨δ, bounded, fit, bound⟩ := ih ht tail h
        exact ⟨0 :: δ, .cons ⟨le_rfl, pos.le⟩ bounded, by simpa [spend] using fit,
          by simpa [increase] using bound⟩
      cases b with
      | false => exact skip (by simpa [pick] using sub)
      | true =>
        have h : zs.Sublist (i.hit :: (pick rows y).map Row.hit) := by
          simpa [pick] using sub
        cases h with
        | cons _ s => exact skip s
        | cons_cons _ s =>
          rename_i ws
          obtain ⟨δ, bounded, fit, bound⟩ := ih ht tail s
          refine ⟨deviation c i :: δ, .cons ⟨pos.le, le_rfl⟩ bounded, ?_, ?_⟩
          · change _ = ((i.hit.charge + price ws : Nat) : ℝ) / u
            rw [Nat.cast_add, add_div, ← eq, ← fit]
            simp [spend, pos]
          · change _ = ((i.hit.gain + reward ws : Nat) : ℝ) / c
            rw [Nat.cast_add, add_div, ← bound]
            simp [increase, deviation]

theorem scaled_le {u m n : Nat} (hu : 0 < u) :
    (m : ℝ) / u ≤ (n : ℝ) / u ↔ m ≤ n := by
  rw [div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hu : (0 : ℝ) < u), Nat.cast_le]

private theorem bound_by_support {a : Data} {x y : List Bool} {δ : List ℝ}
    (ok : well a) (len : y.length = a.rows.length) (h : allowed a δ) :
    ∃ zs : List Item, zs.Sublist (hits a y) ∧ price zs ≤ a.cap ∧
      objective a x y δ ≤ ((base a x y + reward zs : Nat) : ℝ) / a.costDen := by
  obtain ⟨_, _, _, hc, hu, _, recip⟩ := ok
  obtain ⟨zs, sub, fit, bound⟩ := to_support hc hu recip h.1 y len
  refine ⟨zs, sub, (scaled_le hu).mp (fit.trans h.2), ?_⟩
  rw [objective, Nat.cast_add, add_div]
  exact add_le_add le_rfl bound

private theorem realize_support {a : Data} {x y : List Bool} {zs : List Item}
    (ok : well a) (len : y.length = a.rows.length)
    (sub : zs.Sublist (hits a y)) (fit : price zs ≤ a.cap) :
    ∃ δ, allowed a δ ∧ objective a x y δ = ((base a x y + reward zs : Nat) : ℝ) / a.costDen := by
  obtain ⟨_, _, _, hc, hu, _, recip⟩ := ok
  obtain ⟨δ, bounded, cost, gain⟩ := of_support hc hu recip len sub
  refine ⟨δ, ⟨bounded, cost.le.trans ((scaled_le hu).mpr fit)⟩, ?_⟩
  rw [objective, gain, Nat.cast_add, add_div]

theorem threshold_iff {a : Data} {m : Nat} (ok : well a) :
    (m : ℝ) / a.costDen ≤ threshold a ↔ a.negative = false ∧ m ≤ a.limit := by
  have hc : (0 : ℝ) < a.costDen := Nat.cast_pos.mpr ok.2.2.2.1
  cases sign : a.negative with
  | false => simp [threshold, sign, scaled_le ok.2.2.2.1]
  | true =>
    have hp : (0 : ℝ) < (a.limit : ℝ) + 1 :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
    have bad := (neg_neg_of_pos hp).trans_le (Nat.cast_nonneg m)
    rw [threshold, sign, ite_eq_left rfl, div_le_div_iff_of_pos_right hc]
    exact iff_of_false bad.not_ge (fun h => Bool.noConfusion h.1)

theorem robust_iff {a : Data} {x y : List Bool} (ok : well a) (len : y.length = a.rows.length) :
    robust a x y ↔ a.negative = false ∧ passes a x y := by
  constructor
  · intro h
    have all : ∀ zs : List Item, zs.Sublist (hits a y) → price zs ≤ a.cap →
        a.negative = false ∧ base a x y + reward zs ≤ a.limit := by
      intro zs sub fit
      obtain ⟨δ, allowedδ, eq⟩ := realize_support (x := x) ok len sub fit
      exact (threshold_iff ok).mp (eq.ge.trans (h δ allowedδ))
    exact ⟨(all [] (List.nil_sublist _) (Nat.zero_le _)).1, fun zs s f => (all zs s f).2⟩
  · rintro ⟨sign, h⟩ δ allowedδ
    obtain ⟨zs, sub, fit, bound⟩ := bound_by_support (x := x) ok len allowedδ
    exact bound.trans ((threshold_iff ok).mpr ⟨sign, h zs sub fit⟩)

/-- Each feasible plan admits a worst real perturbation, including when
    no positive deviation fits the budget. -/
theorem attained {coupled : Bool} {a : Data} {x y : List Bool}
    (ok : well a) (plan : feasible coupled a x y) :
    ∃ δ, allowed a δ ∧ ∀ δ', allowed a δ' → objective a x y δ' ≤ objective a x y δ := by
  have hc := ok.2.2.2.1
  have pos := Nat.mul_pos ok.2.2.2.2.1 hc
  have recip : ∀ i ∈ hits a y, i.charge * i.gain = a.unitDen * a.costDen := by
    intro i hi
    obtain ⟨r, mem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨p, inFilter, rfl⟩ := List.mem_map.mp mem
    exact ok.2.2.2.2.2.2 _ (List.of_mem_zip (List.mem_filter.mp inFilter).1).1
  obtain ⟨kept, rest, validSplit⟩ := certificate pos recip a.cap
  obtain ⟨zs, perm, sub⟩ :=
    List.exists_perm_sublist (List.sublist_append_left kept rest) validSplit.1
  have fit : price zs ≤ a.cap := by
    unfold price
    rw [(perm.map Item.charge).sum_nat]
    exact validSplit.2.2.1
  obtain ⟨δ, allowedδ, eq⟩ := realize_support (x := x) ok plan.2.1 sub fit
  refine ⟨δ, allowedδ, ?_⟩
  intro δ' h
  obtain ⟨ws, s, f, bound⟩ := bound_by_support (x := x) ok plan.2.1 h
  rw [eq]
  apply bound.trans
  apply (scaled_le hc).mpr
  apply Nat.add_le_add_left
  unfold reward
  rw [(perm.map Item.gain).sum_nat]
  exact best pos recip validSplit ws s f

theorem continuous_iff (coupled unitOnly : Bool) (a : Data) :
    continuous coupled unitOnly a ↔ accepts coupled unitOnly a := by
  constructor
  · rintro ⟨ok, unit, x, y, plan, h⟩
    obtain ⟨sign, bound⟩ := (robust_iff ok plan.2.1).mp h
    exact ⟨ok, sign, fun ht => (unit_budget_iff ok).mp (unit ht), x, y, plan, bound⟩
  · rintro ⟨ok, sign, unit, x, y, plan, h⟩
    exact ⟨ok, fun ht => (unit_budget_iff ok).mpr (unit ht), x, y, plan,
      (robust_iff ok plan.2.1).mpr ⟨sign, h⟩⟩

end Selection
