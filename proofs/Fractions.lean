import ReductionTime
import Membership
import Bridge
import Continuous

/- Each fraction is a pair of binary naturals. Repeated denominators and
   unreduced fractions are allowed. A negative threshold means -(n+1)/d. -/
namespace Selection.Fractions

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

structure Entry where
  fixed : Nat × Nat
  nominal : Nat × Nat
  dev : Nat × Nat

structure Input where
  rows : List Entry
  budget : Nat × Nat
  limit : Nat × Nat
  negative : Bool
  p : Nat
  k : Nat

enc_structure encEntry : Entry where
  fixed : (encProd encNat encNat), nominal : (encProd encNat encNat),
  dev : (encProd encNat encNat)

enc_structure encInput : Input where
  rows : (encList encEntry), budget : (encProd encNat encNat),
  limit : (encProd encNat encNat), negative : encBool, p : encNat, k : encNat

attribute [fun_prop] encEntry_fixed_polyTime encEntry_nominal_polyTime encEntry_dev_polyTime
  encEntry_mk_polyTime encInput_rows_polyTime encInput_budget_polyTime encInput_limit_polyTime
  encInput_negative_polyTime encInput_p_polyTime encInput_k_polyTime encInput_mk_polyTime

def valid (a : Input) : Prop :=
  0 < a.rows.length ∧ a.p ≤ a.rows.length ∧ a.k ≤ a.p ∧
  0 < a.limit.2 ∧ 0 < a.budget.2 ∧ 0 < a.budget.1 ∧
  ∀ i ∈ a.rows, 0 < i.fixed.2 ∧ 0 < i.nominal.2 ∧ 0 < i.dev.2 ∧ 0 < i.dev.1

def factor (i : Entry) := i.fixed.2 * i.nominal.2 * i.dev.2
def scale (a : Input) := (a.rows.map factor).prod
def units (a : Input) := (a.rows.map fun i => i.dev.1).prod
def costDen (a : Input) := a.limit.2 * scale a
def unitDen (a : Input) := a.budget.2 * units a
def liftNum (b : Nat) (x : Nat × Nat) := x.1 * (b / x.2)

def row (a : Input) (i : Entry) : Row :=
  ⟨liftNum (costDen a) i.fixed, liftNum (costDen a) i.nominal,
    ⟨liftNum (unitDen a) i.dev.swap, liftNum (costDen a) i.dev⟩⟩

def convert (a : Input) : Data :=
  ⟨a.rows.map (row a), costDen a, unitDen a, a.budget.1 * units a,
    if a.negative then (a.limit.1 + 1) * scale a - 1 else a.limit.1 * scale a,
    a.negative, a.p, a.k⟩

theorem convert_time : ComputableInPolyTime convert encInput encData := by
  have hs : ComputableInPolyTime scale encInput encNat := by unfold scale factor; fun_prop
  have hu : ComputableInPolyTime units encInput encNat := by unfold units; fun_prop
  have hc := binary_mul' (encInput_limit_polyTime id').snd' hs
  have hd := binary_mul' (encInput_budget_polyTime id').snd' hu
  have hr : ComputableInPolyTime (fun a => a.rows.map (row a)) encInput (encList encRow) := by
    refine mapWithInput (encInput_rows_polyTime id') ?_
    have h := fst encInput encEntry
    have hi := snd encInput encEntry
    have hf := encEntry_fixed_polyTime hi
    have hn := encEntry_nominal_polyTime hi
    have hv := encEntry_dev_polyTime hi
    exact encRow_mk_polyTime (binary_mul' hf.fst' (binary_div' (hc.comp h) hf.snd'))
      (binary_mul' hn.fst' (binary_div' (hc.comp h) hn.snd'))
      (encHit_mk_polyTime (binary_mul' hv.snd' (binary_div' (hd.comp h) hv.fst'))
        (binary_mul' hv.fst' (binary_div' (hc.comp h) hv.snd')))
  have hl := (encInput_limit_polyTime id').fst'
  have hn := encInput_negative_polyTime id'
  exact encData_mk_polyTime hr hc hd (binary_mul' (encInput_budget_polyTime id').fst' hu)
    (ComputableInPolyTime.ite hn
      (binary_sub' (binary_mul' (binary_add' hl (const 1)) hs) (const 1)) (binary_mul' hl hs))
    hn (encInput_p_polyTime id') (encInput_k_polyTime id')

private theorem cross {b : Nat} (x : Nat × Nat) (h : x.2 ∣ b) :
    liftNum b x * x.2 = x.1 * b := by
  rw [liftNum, Nat.mul_assoc, Nat.div_mul_cancel h]

/-- All four fields represent the exact input values, including 1/d. -/
theorem row_exact {a : Input} {i : Entry} (hi : i ∈ a.rows) :
    (row a i).fixed * i.fixed.2 = i.fixed.1 * costDen a ∧
    (row a i).nominal * i.nominal.2 = i.nominal.1 * costDen a ∧
    (row a i).hit.gain * i.dev.2 = i.dev.1 * costDen a ∧
    (row a i).hit.charge * i.dev.1 = i.dev.2 * unitDen a := by
  have h : factor i ∣ scale a := List.dvd_prod (List.mem_map_of_mem hi)
  have hd : factor i ∣ costDen a := h.trans (Nat.dvd_mul_left _ _)
  have hf : i.fixed.2 * i.nominal.2 ∣ costDen a := (Nat.dvd_mul_right _ i.dev.2).trans hd
  have hu : i.dev.1 ∣ units a := List.dvd_prod (List.mem_map_of_mem hi)
  exact ⟨cross _ ((Nat.dvd_mul_right _ _).trans hf), cross _ ((Nat.dvd_mul_left _ _).trans hf),
    cross _ ((Nat.dvd_mul_left _ _).trans hd), cross i.dev.swap (hu.trans (Nat.dvd_mul_left _ _))⟩

private theorem mul_pos_iff (x y : Nat) : 0 < x * y ↔ 0 < x ∧ 0 < y :=
  ⟨fun h => ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩, fun h => Nat.mul_pos h.1 h.2⟩

private theorem prod_pos_iff (xs : List Entry) (f : Entry → Nat) :
    0 < (xs.map f).prod ↔ ∀ i ∈ xs, 0 < f i := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.prod_cons, mul_pos_iff, ih, List.forall_mem_cons]

private theorem positive (a : Input) :
    (0 < costDen a ∧ 0 < unitDen a ∧ 0 < a.budget.1 * units a) ↔
    0 < a.limit.2 ∧ 0 < a.budget.2 ∧ 0 < a.budget.1 ∧
    ∀ i ∈ a.rows, 0 < i.fixed.2 ∧ 0 < i.nominal.2 ∧ 0 < i.dev.2 ∧ 0 < i.dev.1 := by
  simp only [costDen, unitDen, scale, units, mul_pos_iff, prod_pos_iff, factor]
  constructor
  · rintro ⟨⟨l, f⟩, ⟨b, u⟩, n, _⟩
    exact ⟨l, b, n, fun i h => ⟨(f i h).1.1, (f i h).1.2, (f i h).2, u i h⟩⟩
  · rintro ⟨l, b, n, f⟩
    have u := fun i h => (f i h).2.2.2
    exact ⟨⟨l, fun i h => ⟨⟨(f i h).1, (f i h).2.1⟩, (f i h).2.2.1⟩⟩, ⟨b, u⟩, n, u⟩

theorem well_iff (a : Input) : well (convert a) ↔ valid a := by
  simp only [well, valid, convert, List.length_map, ← positive a]
  constructor
  · rintro ⟨hn, hp, hk, hc, hu, hb, _⟩
    exact ⟨hn, hp, hk, hc, hu, hb⟩
  · rintro ⟨hn, hp, hk, hc, hu, hb⟩
    refine ⟨hn, hp, hk, hc, hu, hb, ?_⟩
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    obtain ⟨_, _, hd, hv⟩ := ((positive a).mp ⟨hc, hu, hb⟩).2.2.2 i hi
    obtain ⟨_, _, gain, charge⟩ := row_exact hi
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hv hd)
    rw [Nat.mul_mul_mul_comm, charge, gain]
    ac_rfl

theorem unit_iff {a : Input} (h : valid a) :
    (convert a).cap = (convert a).unitDen ↔ a.budget.1 = a.budget.2 := by
  have hu : 0 < units a := Nat.pos_of_mul_pos_left ((well_iff a).mpr h).2.2.2.2.1
  exact ⟨Nat.eq_of_mul_eq_mul_right hu, fun e => congrArg (· * units a) e⟩

noncomputable def value (q : Nat × Nat) : ℝ := (q.1 : ℝ) / q.2

noncomputable def bound (a : Input) : ℝ :=
  if a.negative then -((a.limit.1 : ℝ) + 1) / a.limit.2 else value a.limit

def selected (xs : List ℝ) (x : List Bool) : List ℝ :=
  ((xs.zip x).filter (fun p => p.2)).map Prod.fst

/-- The real-valued decision predicate, without any integer scaling. -/
def decision (coupled unitOnly : Bool) (p k : Nat) (f c d : List ℝ) (Γ t : ℝ) : Prop :=
  (unitOnly = true → Γ = 1) ∧ ∃ x y : List Bool,
  (x.length = d.length ∧ y.length = d.length ∧
    (if coupled then
      (selected f x).length = p ∧ (selected c y).length = p ∧ p - k ≤ both x y
    else
      (selected f x).length + (selected c y).length = p ∧ both x y = 0)) ∧
  ∀ δ : List ℝ,
    (List.Forall₂ (fun r z => 0 ≤ z ∧ z ≤ r) d δ ∧
      (List.zipWith (fun r z => if 0 < z then 1 / r else 0) d δ).sum ≤ Γ) →
    (selected f x).sum + (selected c y).sum + increase y δ ≤ t

def yes (coupled unitOnly : Bool) (a : Input) : Prop :=
  valid a ∧ decision coupled unitOnly a.p a.k (a.rows.map fun i => value i.fixed)
    (a.rows.map fun i => value i.nominal) (a.rows.map fun i => value i.dev)
    (value a.budget) (bound a)

private theorem selected_map (xs : List Row) (x : List Bool) (f : Row → ℝ) :
    selected (xs.map f) x = (pick xs x).map f := by
  simp only [selected, pick, List.zip_map_left, List.filter_map, List.map_map]
  rfl

private theorem sum_scaled (xs : List Row) (f : Row → Nat) (b : Nat) :
    (xs.map (fun i => (f i : ℝ) / b)).sum = ((xs.map f).sum : ℝ) / b := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add, add_div]

private theorem continuous_decision (c u : Bool) (a : Data) :
    continuous c u a ↔ well a ∧ decision c u a.p a.k
      (a.rows.map fun i => (i.fixed : ℝ) / a.costDen)
      (a.rows.map fun i => (i.nominal : ℝ) / a.costDen)
      (a.rows.map (deviation a.costDen)) ((a.cap : ℝ) / a.unitDen) (threshold a) := by
  simp only [continuous, decision, feasible, robust, allowed, box, spend, objective, base,
    selected_map, List.length_map, List.forall₂_map_left_iff, List.zipWith_map_left,
    sum_scaled, Nat.cast_add, add_div]

private theorem ratio {n d m b : Nat} (hd : 0 < d) (hb : 0 < b) (h : n * b = m * d) :
    (n : ℝ) / d = (m : ℝ) / b := by
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hd.ne') (Nat.cast_ne_zero.mpr hb.ne'),
    ← Nat.cast_mul, ← Nat.cast_mul, h]

theorem budget_exact {a : Input} (h : valid a) :
    ((convert a).cap : ℝ) / (convert a).unitDen = value a.budget :=
  ratio ((well_iff a).mpr h).2.2.2.2.1 h.2.2.2.2.1 (by simp only [convert, unitDen]; ac_rfl)

theorem threshold_exact {a : Input} (h : valid a) : threshold (convert a) = bound a := by
  have hc : 0 < costDen a := ((well_iff a).mpr h).2.2.2.1
  have hl := h.2.2.2.1
  have hs : 0 < scale a := Nat.pos_of_mul_pos_left hc
  have eq (n : Nat) : ((n * scale a : Nat) : ℝ) / costDen a = (n : ℝ) / a.limit.2 :=
    ratio hc hl (by unfold costDen; ac_rfl)
  cases sign : a.negative with
  | false => simpa only [threshold, convert, bound, value, sign, Bool.false_eq_true, ite_false]
      using eq a.limit.1
  | true =>
    have hpos := Nat.mul_pos (Nat.succ_pos a.limit.1) hs
    simp only [threshold, convert, bound, sign, ite_true, ← Nat.cast_succ, neg_div]
    rw [show ((a.limit.1 + 1) * scale a - 1).succ = (a.limit.1 + 1) * scale a
      from Nat.succ_pred_eq_of_pos hpos]
    exact congrArg Neg.neg (eq (a.limit.1 + 1))

theorem convert_iff (c u : Bool) (a : Input) : continuous c u (convert a) ↔ yes c u a := by
  rw [continuous_decision, well_iff, yes]
  refine and_congr_right fun h => ?_
  have hc : 0 < costDen a := ((well_iff a).mpr h).2.2.2.1
  have rows := h.2.2.2.2.2.2
  rw [threshold_exact h, budget_exact h]
  simp only [convert, List.map_map, Function.comp_def, deviation]
  apply iff_of_eq
  congr 1
  · exact List.map_congr_left fun i hi => ratio hc (rows i hi).1 (row_exact hi).1
  · exact List.map_congr_left fun i hi => ratio hc (rows i hi).2.1 (row_exact hi).2.1
  · exact List.map_congr_left fun i hi => ratio hc (rows i hi).2.2.1 (row_exact hi).2.2.1

/-- Give each coefficient its own copy of the original denominator. -/
def expand (a : Data) : Input :=
  ⟨a.rows.map fun i => ⟨(i.fixed, a.costDen), (i.nominal, a.costDen), (i.hit.gain, a.costDen)⟩,
    (a.cap, a.unitDen), (a.limit, a.costDen), a.negative, a.p, a.k⟩

theorem expand_time : ComputableInPolyTime expand encData encInput := by
  unfold expand
  fun_prop

theorem expand_iff (c u : Bool) {a : Data} (h : well a) : yes c u (expand a) ↔ continuous c u a := by
  have ok : valid (expand a) := by
    obtain ⟨n, p, k, hc, hu, hb, hr⟩ := h
    simp only [valid, expand, List.length_map, List.forall_mem_map]
    refine ⟨n, p, k, hc, hu, hb, fun i hi => ⟨hc, hc, hc, ?_⟩⟩
    exact Nat.pos_of_mul_pos_left ((hr i hi).symm ▸ Nat.mul_pos hu hc)
  rw [continuous_decision, yes, and_iff_right h, and_iff_right ok]
  simp only [expand, List.map_map]
  rfl

theorem np_complete (c u : Bool) : NPComplete encInput {a | yes c u a} := by
  constructor
  · apply PolyTimeReducible.mem_NP _ (mem_np c u)
    exact ⟨convert, convert_time, fun a =>
      (convert_iff c u a).symm.trans (continuous_iff c u (convert a))⟩
  · apply SubsetSum_npHard.trans
    refine ⟨_, expand_time.comp (reduction_time c), fun x => ?_⟩
    exact mem_SubsetSum_iff_sublist.trans
      ((transform_iff c u x.numbers x.target).symm.trans
        ((continuous_iff c u _).symm.trans (expand_iff c u (transform_well c _ _)).symm))

end Selection.Fractions
