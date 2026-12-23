import Transform
import Widths

/- Relate the old anchor predicate to one uniform, input-independent selection
   problem. The first position of each mask is the extra item. Equal-valued
   original rows remain separate positions in the vectors. -/
namespace Selection
open Anchor Anchor.Instance

def mask (x : Choice) := x.anchor :: x.bits

private theorem originals_pick (I : Instance) (f : Nat) (x : Choice) :
    pick (I.values.map (original I f)) x.bits = (I.originals x).map (original I f) := by
  suffices h : ∀ (J : Instance) (b : List Bool) (g : Nat → Row),
      pick (J.values.map g) b = (J.originals ⟨b, false⟩).map g from h I x.bits _
  rintro ⟨vs, pos, t, ht⟩ b g
  induction vs generalizing b with
  | nil => rfl
  | cons a vs ih =>
    have hv : ∀ i ∈ vs, 0 < i := fun i h => pos i (List.mem_cons_of_mem _ h)
    cases b with
    | nil => rfl
    | cons bit bits =>
      specialize ih hv bits
      cases bit
      · exact ih
      · exact congrArg (List.cons (g a)) ih

private theorem picked (c : Bool) (I : Instance) (q k : Nat) (x : Choice) :
    pick (build c I q k).rows (mask x) =
      let f := fee c I q
      (if x.anchor then [anchorRow I f] else []) ++ (I.originals x).map (original I f) := by
  dsimp only
  rw [← originals_pick]
  rcases x with ⟨bits, b⟩
  cases b <;> rfl

private theorem count_pick (c : Bool) (I : Instance) (q k : Nat) (x : Choice) :
    (pick (build c I q k).rows (mask x)).length = I.count x := by
  rw [picked]
  simp only [count, List.length_append, List.length_map]
  cases x.anchor <;> simp [Nat.add_comm]

private theorem both_overlap (x y : Choice) : both (mask x) (mask y) = overlap x y := by
  have h (xs ys : List Bool) : both xs ys = overlap ⟨xs, false⟩ ⟨ys, false⟩ := by
    induction xs generalizing ys with
    | nil => rfl
    | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
        specialize ih ys
        cases x <;> cases y
        · change both xs ys = 0 + overlap ⟨xs, false⟩ ⟨ys, false⟩; omega
        · change both xs ys = 0 + overlap ⟨xs, false⟩ ⟨ys, false⟩; omega
        · change both xs ys = 0 + overlap ⟨xs, false⟩ ⟨ys, false⟩; omega
        · change both xs ys + 1 = 1 + overlap ⟨xs, false⟩ ⟨ys, false⟩
          omega
  have eq := h x.bits y.bits
  rcases x with ⟨xs, a⟩
  rcases y with ⟨ys, b⟩
  cases a <;> cases b
  · exact eq
  · exact eq
  · exact eq
  · exact congrArg Nat.succ eq

private theorem mask_len (c : Bool) (I : Instance) (q k : Nat) (x : Choice) :
    (mask x).length = (build c I q k).rows.length ↔ I.valid x := by
  simp [mask, build, valid]

private theorem feasible_iff (c : Bool) (I : Instance) (q k : Nat) (x y : Choice) :
    feasible c (build c I q k) (mask x) (mask y) ↔
    (if c then I.coupled q k x y else I.single q x y) := by
  simp only [feasible, mask_len, count_pick, both_overlap]
  cases c <;> rfl

private theorem sum_scale {α : Type} (g : Nat) (h : α → Nat) (xs : List α) :
    (xs.map fun x => g * h x).sum = g * (xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem sum_fixed (c : Bool) (I : Instance) (q k : Nat) (x : Choice) :
    ((pick (build c I q k).rows (mask x)).map Row.fixed).sum =
      I.G * (I.count x * fee c I q) := by
  rw [← count_pick c I q k, picked]
  have constant (xs : List Nat) (f : Nat) :
      ((xs.map (original I f)).map Row.fixed).sum = I.G * (xs.length * f) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul,
        Nat.mul_add, original] at *
      omega
  cases x.anchor <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.nil_append,
    List.cons_append, List.map_cons, List.sum_cons, constant, List.length_map,
    List.length_cons, Nat.succ_mul, Nat.mul_add, anchorRow] <;> omega

private theorem base_eq (c : Bool) (I : Instance) (q k : Nat) (x y : Choice) :
    base (build c I q k) (mask x) (mask y) =
      I.G * (I.count x * fee c I q + I.nominal (I.originals y)) := by
  rw [base, sum_fixed, picked, Nat.mul_add]
  apply congrArg (Nat.add _)
  have eq := sum_scale I.G (fun a => I.scale * (I.D + a) - I.rise a) (I.originals y)
  cases y.anchor <;> simpa only [List.map_append, List.sum_append, List.map_nil, List.sum_nil,
    List.map_cons, List.sum_cons, anchorRow, Nat.zero_add, List.map_map, Function.comp_def,
    original, Bool.false_eq_true, ite_false, ite_true, nominal] using eq

private def attack (I : Instance) (xs : List Nat) (b : Bool) : List Prefix.Item :=
  (if b then [⟨I.W, I.G * I.extra⟩] else []) ++ xs.map (fun i => ⟨i, I.G * I.rise i⟩)

private theorem sub_attack (I : Instance) (xs : List Nat) (b : Bool) (zs : List Prefix.Item) :
    zs.Sublist (attack I xs b) ↔
      ∃ ys z, ys.Sublist xs ∧ (z = true → b = true) ∧ zs = attack I ys z := by
  unfold attack
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, List.nil_append, List.sublist_map_iff]
    constructor
    · rintro ⟨ys, h, rfl⟩
      exact ⟨ys, false, h, by simp, rfl⟩
    · rintro ⟨ys, z, h, hz, rfl⟩
      cases z
      · exact ⟨ys, h, rfl⟩
      · exact False.elim (hz rfl)
  | true =>
    simp only [ite_true, List.cons_append, List.nil_append, List.sublist_cons_iff,
      List.sublist_map_iff]
    constructor
    · rintro (⟨ys, h, rfl⟩ | ⟨_, rfl, ys, h, rfl⟩)
      · exact ⟨ys, false, h, fun _ => trivial, rfl⟩
      · exact ⟨ys, true, h, fun _ => trivial, rfl⟩
    · rintro ⟨ys, z, h, _, rfl⟩
      cases z
      · exact Or.inl ⟨ys, h, rfl⟩
      · exact Or.inr ⟨_, rfl, ys, h, rfl⟩

private theorem attack_price (I : Instance) (ys : List Nat) (z : Bool) :
    Prefix.price (attack I ys z) = ys.sum + (if z then I.W else 0) := by
  cases z <;> simp [Prefix.price, attack, Function.comp_def, Nat.add_comm]

private theorem attack_reward (I : Instance) (ys : List Nat) (z : Bool) :
    Prefix.reward (attack I ys z) = I.G * (I.gain ys + (if z then I.extra else 0)) := by
  cases z <;> simp [Prefix.reward, attack, Function.comp_def, sum_scale, gain,
    Nat.mul_add, Nat.add_comm]

private theorem passes_iff (c : Bool) (I : Instance) (q k : Nat) (x y : Choice) :
    passes (build c I q k) (mask x) (mask y) ↔ I.passes q (fee c I q) x y := by
  have h : hits (build c I q k) (mask y) = attack I (I.originals y) y.anchor := by
    rw [hits, picked]
    cases y.anchor <;> simp [attack, anchorRow, original, Function.comp_def]
  unfold passes Instance.passes
  rw [h, base_eq]
  simp only [sub_attack, forall_exists_index, and_imp]
  constructor
  · intro pass ys z hs hz cap
    have r := pass (attack I ys z) ys z hs hz rfl (by rw [attack_price]; exact cap)
    rw [attack_reward, ← Nat.mul_add, Nat.add_assoc, ← Nat.add_assoc (I.nominal _)] at r
    exact r
  · rintro pass _ ys z hs hz rfl cap
    rw [attack_price] at cap
    rw [attack_reward, ← Nat.mul_add, Nat.add_assoc, ← Nat.add_assoc (I.nominal _)]
    exact pass ys z hs hz cap

/-- This predicate contains no source-instance data. The equivalence rewrites
    precisely the output of the reduction, without any promise on its witness. -/
theorem build_iff (c : Bool) (I : Instance) (q k : Nat) :
    (∃ x y, feasible c (build c I q k) x y ∧ passes (build c I q k) x y) ↔
      ∃ xs : List Nat, xs.Sublist I.values ∧ xs.length = q ∧ xs.sum = I.B := by
  have h : (∃ x y : Choice, (if c then I.coupled q k x y else I.single q x y) ∧
      I.passes q (fee c I q) x y) ↔
      ∃ xs : List Nat, xs.Sublist I.values ∧ xs.length = q ∧ xs.sum = I.B := by
    cases c
    · exact I.single_iff q
    · exact I.coupled_iff q k
  rw [← h]
  constructor
  · rintro ⟨x, y, feasible', ok⟩
    obtain ⟨xb, xs, rfl⟩ := List.exists_cons_of_ne_nil
      (show x ≠ [] from fun e => by have := feasible'.1; simp [e, build] at this)
    obtain ⟨yb, ys, rfl⟩ := List.exists_cons_of_ne_nil
      (show y ≠ [] from fun e => by have := feasible'.2.1; simp [e, build] at this)
    exact ⟨⟨xs, xb⟩, ⟨ys, yb⟩, (feasible_iff c I q k ⟨xs, xb⟩ ⟨ys, yb⟩).mp feasible',
      (passes_iff c I q k ⟨xs, xb⟩ ⟨ys, yb⟩).mp ok⟩
  · rintro ⟨x, y, feasible', ok⟩
    exact ⟨mask x, mask y, (feasible_iff c I q k x y).mpr feasible',
      (passes_iff c I q k x y).mpr ok⟩

theorem build_well (c : Bool) (I : Instance) {q k : Nat} (n : q ≤ I.values.length)
    (hk : k ≤ q + 1) : well (build c I q k) := by
  have hs : 0 < I.scale := by
    rw [Widths.scale_eq_prod]
    have aux (vs : List Nat) (h : ∀ v ∈ vs, 0 < v) : 0 < vs.prod := by
      induction vs with
      | nil => decide
      | cons v vs ih =>
        exact Nat.mul_pos (h v (by simp)) (ih fun w hw => h _ (List.mem_cons_of_mem _ hw))
    exact aux _ I.positive
  have hg : 0 < I.G := by have := I.target; unfold G W; omega
  have hd : 0 < I.D := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  refine ⟨Nat.succ_pos _, by simpa [build] using n, hk, Nat.mul_pos hs hd, hg, hg, ?_⟩
  intro r hr
  rcases List.mem_cons.mp hr with rfl | h
  · change I.W * (I.G * I.extra) = I.G * (I.scale * I.D)
    unfold extra D
    rw [Nat.mul_left_comm I.W, Nat.mul_left_comm I.W]
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact (I.unit_reciprocal hx).1

theorem padded_well (c : Bool) (vs : List Nat) (t : Nat) (ht : 0 < t) (k : Nat)
    (hk : k ≤ vs.length + 1) : well (build c (padded vs t ht) vs.length k) :=
  build_well _ _ (by simp [padded]) hk

/-- All allowed overlap bounds work, including complete overlap. -/
theorem padded_iff (c unitOnly : Bool) (vs : List Nat) (t : Nat) (ht : 0 < t) (k : Nat)
    (hk : k ≤ vs.length + 1) :
    accepts c unitOnly (build c (padded vs t ht) vs.length k) ↔
      ∃ ys : List Nat, ys.Sublist vs ∧ ys.sum = t := by
  unfold accepts
  rw [build_iff, pad_iff]
  exact ⟨fun h => h.2.2.2, fun h => ⟨padded_well c vs t ht k hk, rfl, fun _ => rfl, h⟩⟩

theorem transform_well (c : Bool) (vs : List Nat) (t : Nat) :
    well (transform c vs t) := by
  by_cases ht : 0 < t
  · simp only [transform, dite_eq_left ht]
    apply padded_well
    split <;> omega
  · simp only [transform, dite_eq_right ht]
    exact padded_well c [1] 1 (by decide) _ (by split <;> omega)

theorem transform_iff (c unitOnly : Bool) (vs : List Nat) (t : Nat) :
    accepts c unitOnly (transform c vs t) ↔ ∃ ys : List Nat, ys.Sublist vs ∧ ys.sum = t := by
  by_cases ht : 0 < t
  · simp only [transform, dite_eq_left ht]
    exact padded_iff c unitOnly vs t ht _ (by split <;> omega)
  · simp only [transform, dite_eq_right ht]
    refine (padded_iff c unitOnly [1] 1 (by decide) _ (by split <;> omega)).trans ?_
    exact iff_of_true ⟨[1], List.Sublist.refl _, rfl⟩ ⟨[], List.nil_sublist _, by simp; omega⟩

end Selection
