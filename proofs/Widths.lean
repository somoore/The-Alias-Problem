import Anchor

/- Bit sizes of the integer representation used by Anchor.from_subset_sum.
   Each input occurrence and the target occupy at least one bit. -/
namespace Widths
open Anchor

def inputBits (vs : List Nat) (t : Nat) : Nat :=
  (vs.map fun x => x.log2 + 1).sum + (t.log2 + 1)

theorem scale_eq_prod (I : Instance) : I.scale = I.values.prod := by
  rcases I with ⟨xs, pos, B, ht⟩
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have sub : ∀ i ∈ xs, 0 < i := fun i hi => pos i (List.mem_cons_of_mem x hi)
    change x * (Instance.mk xs sub B ht).scale = (x :: xs).prod
    rw [ih sub, List.prod_cons]

private theorem scale_bound (vs : List Nat) (t : Nat) (ht : 0 < t) :
    (padded vs t ht).scale ≤ 2 ^ inputBits vs t := by
  have ones (n : Nat) : (List.replicate n 1 : List Nat).prod = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  rw [scale_eq_prod]
  simp only [padded, List.prod_append, ones, Nat.mul_one]
  induction vs with
  | nil => exact Nat.two_pow_pos _
  | cons x xs ih =>
    have len : inputBits (x :: xs) t = (x.log2 + 1) + inputBits xs t := by
      simp [inputBits, Nat.add_assoc]
    rw [len, Nat.pow_add, List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul Nat.lt_log2_self ih

private theorem padded_sum (vs : List Nat) (m : Nat) :
    (vs.map Nat.succ ++ List.replicate m 1).sum = vs.sum + vs.length + m := by
  induction vs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.cons_append, List.sum_cons, ih, List.length_cons]
    omega

private theorem small_inputs (vs : List Nat) (t : Nat) :
    vs.length < inputBits vs t ∧
    vs.sum + 3 * vs.length + t + 1 ≤ 2 ^ (2 * inputBits vs t) := by
  induction vs with
  | nil =>
    have le : t + 1 ≤ 2 ^ (t.log2 + 1) := Nat.lt_log2_self
    simp only [inputBits, List.map_nil, List.sum_nil, List.length_nil, Nat.mul_zero, Nat.zero_add]
    exact ⟨by omega, Nat.le_trans le (Nat.pow_le_pow_right (by decide) (by omega))⟩
  | cons x xs ih =>
    have len : inputBits (x :: xs) t = (x.log2 + 1) + inputBits xs t := by
      simp [inputBits, Nat.add_assoc]
    rw [len, List.length_cons, List.sum_cons]
    obtain ⟨l, h⟩ := ih
    refine ⟨by omega, ?_⟩
    let b := x.log2 + 1
    let z := 2 ^ (2 * inputBits xs t)
    have hz : 2 ≤ z := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
    have hz4 : 4 ≤ z := Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) (by omega)
    have hx : x + 1 ≤ 2 ^ b := Nat.lt_log2_self
    have h2 : 2 ≤ 2 ^ b := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by unfold b; omega)
    rw [Nat.mul_add 2 b, Nat.pow_add, Nat.two_mul b, Nat.pow_add]
    have h1 := Nat.mul_le_mul hx h2
    have h3 := Nat.mul_le_mul h1 (Nat.le_refl z)
    have h4 := Nat.mul_le_mul_left x hz
    rw [show (x + 1) * 2 * z = x * z * 2 + 2 * z by
      rw [Nat.mul_right_comm, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_comm z 2]] at h3
    change _ ≤ 2 ^ b * 2 ^ b * z
    omega

/-- Intermediates and output coefficients of one non-anchor row.
    The normalized support charge is x/G. The cost denominator is scale * D. -/
structure RowBound (I : Instance) (x b : Nat) : Prop where
  charge : x < 2 ^ b
  offset : I.D + x < 2 ^ b
  scaled : I.scale * (I.D + x) < 2 ^ b
  gain : I.rise x < 2 ^ b
  nominal : I.scale * (I.D + x) - I.rise x < 2 ^ b
  costNum : I.G * (I.scale * (I.D + x) - I.rise x) < 2 ^ b
  gainNum : I.G * I.rise x < 2 ^ b
  reciprocal : x * (I.G * I.rise x) < 2 ^ b

/-- The normalized cost and support denominators, their product, and
    every numerator fit in b bits. Includes the anchor and parameter k. -/
structure Bounded (I : Instance) (q b : Nat) : Prop where
  rows : I.values.length + 1 < 2 ^ b
  size : q + 1 < 2 ^ b
  overlap : ∀ k, k ≤ q + 1 → k < 2 ^ b
  sum : I.values.sum < 2 ^ b
  target : I.B < 2 ^ b
  targetSucc : I.B + 1 < 2 ^ b
  anchor : I.W < 2 ^ b
  capacity : I.W + I.B < 2 ^ b
  factor : I.D < 2 ^ b
  scale : I.scale < 2 ^ b
  supportDen : I.G < 2 ^ b
  costDen : I.scale * I.D < 2 ^ b
  common : I.G * (I.scale * I.D) < 2 ^ b
  extra : I.extra < 2 ^ b
  extraNum : I.G * I.extra < 2 ^ b
  extraProduct : I.W * (I.G * I.extra) < 2 ^ b
  multiple : q * I.D < 2 ^ b
  cutoff : q * I.D + I.B < 2 ^ b
  threshold : I.threshold q < 2 ^ b
  thresholdNum : I.G * I.threshold q < 2 ^ b
  fixed : I.fixed q < 2 ^ b
  fixedNum : I.G * I.fixed q < 2 ^ b
  row : ∀ x ∈ I.values, RowBound I x b

private theorem plus_bit {x y a : Nat} (u : x ≤ 2 ^ a) (v : y ≤ 2 ^ a) :
    x + y ≤ 2 ^ (a + 1) := by
  rw [Nat.pow_succ]; omega

private theorem times_bits {x y a b : Nat} (u : x ≤ 2 ^ a) (v : y ≤ 2 ^ b) :
    x * y ≤ 2 ^ (a + b) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul u v

private theorem grow {x a b : Nat} (u : x ≤ 2 ^ a) (v : a ≤ b) : x ≤ 2 ^ b :=
  Nat.le_trans u (Nat.pow_le_pow_right (by decide) v)

private theorem fit {x a b : Nat} (u : x ≤ 2 ^ a) (v : a < b) : x < 2 ^ b :=
  Nat.lt_of_le_of_lt u (Nat.pow_lt_pow_right (by decide) v)

private theorem member_le {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

private theorem coefficients (I : Instance) (q L : Nat)
    (qL : q < L) (rows : I.values.length + 1 ≤ I.W)
    (cap : I.W + I.B ≤ 2 ^ (2 * L)) (sc : I.scale ≤ 2 ^ L) :
    Bounded I q (12 * L) := by
  have w : I.W ≤ 2 ^ (2 * L) := by omega
  have b : I.B ≤ 2 ^ (2 * L) := by omega
  have bs : I.B + 1 ≤ 2 ^ (2 * L) := by
    have : 0 < I.W := Nat.succ_pos _
    omega
  have g : I.G ≤ 2 ^ (2 * L) := by unfold Instance.G; omega
  have p : q + 1 ≤ 2 ^ L := by have := Nat.lt_two_pow_self (n := L); omega
  have d : I.D ≤ 2 ^ (4 * L) := grow (times_bits w bs) (by omega)
  have cost := times_bits sc d
  have extra := times_bits sc bs
  have mult := times_bits (show q ≤ 2 ^ L by omega) d
  have cutoff := plus_bit mult (grow b (by omega))
  have level := times_bits sc cutoff
  have fixed := plus_bit level (grow sc (by omega))
  have s : I.values.sum ≤ 2 ^ (2 * L) := by unfold Instance.W at w; omega
  refine {
    rows := fit (Nat.le_trans rows w) (by omega)
    size := fit p (by omega)
    overlap := fun _ hk => fit (Nat.le_trans hk p) (by omega)
    sum := fit s (by omega)
    target := fit b (by omega)
    targetSucc := fit bs (by omega)
    anchor := fit w (by omega)
    capacity := fit cap (by omega)
    factor := fit d (by omega)
    scale := fit sc (by omega)
    supportDen := fit g (by omega)
    costDen := fit cost (by omega)
    common := fit (times_bits g cost) (by omega)
    extra := fit extra (by omega)
    extraNum := fit (times_bits g extra) (by omega)
    extraProduct := fit (times_bits w (times_bits g extra)) (by omega)
    multiple := fit mult (by omega)
    cutoff := fit cutoff (by omega)
    threshold := fit level (by omega)
    thresholdNum := fit (times_bits g level) (by omega)
    fixed := fit fixed (by omega)
    fixedNum := fit (times_bits g fixed) (by omega)
    row := ?_
  }
  intro x hx
  have xw := Nat.le_trans (member_le hx) s
  have offset := plus_bit d (grow xw (by omega))
  have scaled := times_bits sc offset
  have gain := Nat.le_trans (Nat.div_le_self _ x) cost
  have nominal := Nat.le_trans (Nat.sub_le _ (I.rise x)) scaled
  exact {
    charge := fit xw (by omega)
    offset := fit offset (by omega)
    scaled := fit scaled (by omega)
    gain := fit gain (by omega)
    nominal := fit nominal (by omega)
    costNum := fit (times_bits g nominal) (by omega)
    gainNum := fit (times_bits g gain) (by omega)
    reciprocal := fit (times_bits xw (times_bits g gain)) (by omega)
  }

/-- The reduction has 2q + 1 rows and each scalar fits in 12L bits,
    where L counts the binary digits of the input numbers and target. -/
theorem padded_widths (vs : List Nat) (t : Nat) (ht : 0 < t) :
    let I := padded vs t ht
    let q := vs.length
    I.values.length + 1 = 2 * q + 1 ∧ q < inputBits vs t ∧
      Bounded I q (12 * inputBits vs t) := by
  obtain ⟨l, h⟩ := small_inputs vs t
  refine ⟨?_, l, coefficients _ _ _ l ?_ ?_ (scale_bound vs t ht)⟩
  · simp [padded, Nat.two_mul]
  · simp only [Instance.W, padded, List.length_append, List.length_map,
      List.length_replicate, padded_sum]
    omega
  · simp only [Instance.W, padded, padded_sum]
    omega

end Widths

#print axioms Widths.padded_widths
