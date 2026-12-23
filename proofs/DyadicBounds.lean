import Dyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The reciprocal comparison is done entirely with integers. Each
   individual charge is bounded by the tangent at p and an explicit
   quadratic error. Summing these bounds separates the two cases. -/
namespace Near
namespace Input

variable (I : Input)

theorem sum_lt_W : I.values.sum < I.W := Nat.lt_size_self _

theorem B_lt_W : I.B < I.W := I.bounded.trans_lt I.sum_lt_W

theorem W_pos : 0 < I.W := Nat.two_pow_pos _

theorem p_le_N : I.p ≤ I.N := by
  have h : I.p - 1 < I.N := Nat.lt_size_self _
  omega

theorem W_le_U : I.W ≤ I.U := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem J_pos : 0 < I.J :=
  Nat.mul_pos (Nat.mul_pos (by decide) (I.hp.trans_le I.p_le_N)) I.W_pos

theorem D_pos : 0 < I.D := Nat.mul_pos I.J_pos (I.W_pos.trans_le I.W_le_U)

theorem J_le_D : I.J ≤ I.D := Nat.le_mul_of_pos_right _ (I.W_pos.trans_le I.W_le_U)

theorem lt_W {v : Nat} (hv : v ∈ I.values) : v < I.W := by
  apply Nat.lt_of_le_of_lt _ I.sum_lt_W
  suffices ∀ xs : List Nat, v ∈ xs → v ≤ xs.sum from this _ hv
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro h
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := ih hm
      omega

theorem scale_bound : 2 * I.p * I.W ≤ I.J / 8 := by
  rw [J, show 16 * I.N * I.W = 8 * (2 * I.N * I.W) by ring,
    Nat.mul_div_cancel_left _ (by decide)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ I.p_le_N)

private theorem offsets {v : Nat} (hv : v ∈ I.values) :
    2 * I.p * v < 2 * I.p * I.W ∧ 2 * I.B - 1 < 2 * I.p * I.W := by
  have h := Nat.le_mul_of_pos_left I.W I.hp
  have := I.B_lt_W
  exact ⟨Nat.mul_lt_mul_of_pos_left (I.lt_W hv) (Nat.mul_pos (by decide) I.hp),
    by rw [Nat.mul_assoc 2 I.p I.W]; omega⟩

theorem g_eq {v : Nat} (hv : v ∈ I.values) :
    I.g v + 2 * I.p * v + 1 = I.p * I.D + 2 * I.B := by
  have := I.offsets hv
  have := I.scale_bound
  have := I.J_le_D
  have := Nat.le_mul_of_pos_left I.D I.hp
  have := I.target
  unfold g
  omega

theorem g_lower {v : Nat} (hv : v ∈ I.values) : I.p * I.D < I.g v + I.J / 8 := by
  have := I.offsets hv
  have := I.scale_bound
  have := I.g_eq hv
  have := I.target
  omega

theorem g_upper {v : Nat} (hv : v ∈ I.values) : I.g v < I.p * I.D + I.J / 8 := by
  have := I.offsets hv
  have := I.scale_bound
  have := I.g_eq hv
  omega

theorem g_pos {v : Nat} (hv : v ∈ I.values) : 0 < I.g v := by
  have := I.g_lower hv
  have := I.J_le_D
  have := Nat.le_mul_of_pos_left I.D I.hp
  omega

theorem full_cost {v : Nat} (hv : v ∈ I.values) :
    I.m v + I.g v = (I.p + 1) * I.D + I.J * v := by
  have := I.g_eq hv
  have := I.offsets hv
  have := I.scale_bound
  have := I.J_le_D
  have := I.target
  rw [m, Nat.succ_mul I.p I.D]
  omega

theorem m_pos {v : Nat} (hv : v ∈ I.values) : 0 < I.m v := by
  have h := I.full_cost hv
  rw [Nat.succ_mul] at h
  have := I.g_upper hv
  have := I.J_le_D
  omega

theorem close {v : Nat} (hv : v ∈ I.values) :
    0 < I.m v ∧ (I.m v - I.D + (I.D - I.m v)) * 2 ^ I.n < I.D ∧
      (I.g v - I.p * I.D + (I.p * I.D - I.g v)) * 2 ^ I.n < I.D := by
  have step : ∀ a : Nat, a < I.J * I.W → a * 2 ^ I.n < I.D := by
    intro a ha
    rw [D, U, Nat.mul_comm (2 ^ I.n), ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos _)
  have h := I.full_cost hv
  rw [Nat.succ_mul] at h
  have := I.g_upper hv
  have := I.g_lower hv
  have hsmall := Nat.mul_le_mul_left I.J (show v + 1 ≤ I.W from I.lt_W hv)
  rw [Nat.mul_succ] at hsmall
  refine ⟨I.m_pos hv, step _ ?_, step _ ?_⟩ <;> omega

private theorem prod_member {xs : List Nat} {v : Nat} (hv : v ∈ xs) : v ∣ xs.prod := by
  induction xs with
  | nil => simp at hv
  | cons a xs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hv with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

theorem reciprocal {v : Nat} (hv : v ∈ I.values) : I.price v * I.g v = I.R * I.D := by
  have d : I.g v ∣ I.R := prod_member (List.mem_map_of_mem hv)
  exact Nat.div_mul_cancel (Nat.dvd_trans d (Nat.dvd_mul_right _ _))

theorem R_pos : 0 < I.R := by
  suffices ∀ xs : List Nat, (∀ v ∈ xs, 0 < v) → 0 < xs.prod by
    apply this
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact I.g_pos hw
  intro xs
  induction xs with
  | nil => exact fun _ => Nat.zero_lt_one
  | cons a xs ih =>
    intro h
    exact Nat.mul_pos (h a (by simp)) (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem well_data (c : Bool) : Selection.well (I.data c) := by
  have := I.hp
  simp only [Selection.well, data, List.length_map, I.count]
  refine ⟨by omega, by omega, by split <;> omega, I.D_pos, I.R_pos, I.R_pos, ?_⟩
  intro i hi
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
  exact I.reciprocal hv

theorem price_short {xs : List Nat} (sub : xs.Sublist I.values) (len : xs.length < I.p) :
    (xs.map I.price).sum ≤ I.R := by
  have each {v : Nat} (hv : v ∈ I.values) : xs.length * I.price v ≤ I.R := by
    have h := Nat.mul_le_mul_right I.D (show xs.length + 1 ≤ I.p from len)
    rw [Nat.succ_mul] at h
    have hd := I.J_le_D
    have hl := I.g_lower hv
    have le : xs.length * I.D ≤ I.g v := by omega
    apply Nat.le_of_mul_le_mul_right _ I.D_pos
    rw [← I.reciprocal hv, Nat.mul_comm xs.length, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ le
  have total (ys : List Nat) (s : ys.Sublist I.values) :
      xs.length * (ys.map I.price).sum ≤ ys.length * I.R := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have t := (List.Sublist.cons a (List.Sublist.refl ys)).trans s
      rw [List.map_cons, List.sum_cons, Nat.mul_add, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add (ih t) (each (s.subset (by simp)))
  by_cases hx : xs.length = 0
  · simp [List.length_eq_zero_iff.mp hx]
  exact Nat.le_of_mul_le_mul_left (total xs sub) (Nat.pos_of_ne_zero hx)

/-- With y = pD, the error after clearing denominators is (g - y)².
    The bound 2 b² ≤ g keeps it below half a unit per row. -/
private theorem quadratic {g y b : Nat} (lo : y < g + b) (hi : g < y + b)
    (small : 2 * b * b ≤ g) :
    2 * y * g ≤ y * y + g * g ∧ 2 * (y * y + g * g) ≤ 4 * y * g + g := by
  have h₁ : (0 : ℤ) ≤ g + (b : ℤ) - y := by omega
  have h₂ : (0 : ℤ) ≤ y + (b : ℤ) - g := by omega
  constructor
  · apply Int.ofNat_le.mp
    push_cast
    linarith only [sq_nonneg ((g : ℤ) - y)]
  · have h₃ := Int.ofNat_le.mpr small
    apply Int.ofNat_le.mp
    push_cast at h₃ ⊢
    linarith only [Int.mul_nonneg h₁ h₂, h₃]

private theorem error_bound {v : Nat} (hv : v ∈ I.values) :
    2 * (2 * I.p * I.W) * (2 * I.p * I.W) ≤ I.g v := by
  have h := Nat.mul_le_mul_right I.W I.p_le_N
  have step := Nat.mul_le_mul h I.W_le_U
  have large : 2 * 2 * (2 * I.p * I.W) * (2 * I.p * I.W) ≤ I.p * I.D := by
    rw [D, J]
    linarith only [Nat.mul_le_mul_left I.p step]
  have := I.g_lower hv
  have := I.J_le_D
  have := Nat.le_mul_of_pos_left I.D I.hp
  linarith only [large, show I.p * I.D ≤ 2 * I.g v by omega]

private theorem row_bounds {v : Nat} (hv : v ∈ I.values) :
    I.R * (I.p * I.D + 2 * I.p * v + 1) ≤ I.p * I.p * I.D * I.price v + I.R * (2 * I.B) ∧
    2 * (I.p * I.p * I.D * I.price v + I.R * (2 * I.B)) ≤
      2 * I.R * (I.p * I.D + 2 * I.p * v + 1) + I.R := by
  have eq := I.g_eq hv
  have := I.offsets hv
  have := I.target
  obtain ⟨low, high⟩ := quadratic (y := I.p * I.D) (by omega) (by omega) (I.error_bound hv)
  have lo : 2 * I.R * (I.p * I.D) ≤ I.p * I.p * I.D * I.price v + I.R * I.g v := by
    apply Nat.le_of_mul_le_mul_right _ (I.g_pos hv)
    linarith only [Nat.mul_le_mul_left I.R low,
      congrArg (fun x => I.p * I.p * I.D * x) (I.reciprocal hv)]
  have hi : 2 * (I.p * I.p * I.D * I.price v + I.R * I.g v) ≤
      4 * I.R * (I.p * I.D) + I.R := by
    apply Nat.le_of_mul_le_mul_right _ (I.g_pos hv)
    linarith only [Nat.mul_le_mul_left I.R high,
      congrArg (fun x => I.p * I.p * I.D * x) (I.reciprocal hv)]
  have h := congrArg (fun x => I.R * x) eq
  constructor
  · linarith only [lo, h]
  · linarith only [hi, h]

private theorem sum_bounds {xs : List Nat} (sub : xs.Sublist I.values) :
    I.R * (xs.length * (I.p * I.D) + 2 * I.p * xs.sum + xs.length) ≤
      I.p * I.p * I.D * (xs.map I.price).sum + I.R * (2 * I.B) * xs.length ∧
    2 * (I.p * I.p * I.D * (xs.map I.price).sum + I.R * (2 * I.B) * xs.length) ≤
      2 * I.R * (xs.length * (I.p * I.D) + 2 * I.p * xs.sum + xs.length) + I.R * xs.length := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    obtain ⟨low, high⟩ := I.row_bounds (sub.subset (show v ∈ v :: xs by simp))
    obtain ⟨l, h⟩ := ih ((List.Sublist.cons v (List.Sublist.refl xs)).trans sub)
    rw [List.length_cons, List.sum_cons, List.map_cons, List.sum_cons]
    constructor
    · linarith only [low, l]
    · linarith only [high, h]

/-- In real units the sum lies at least 1/(2pD) below budget or at
    least 1/(pD) above it. Here D = 2A and R is the charge denominator. -/
theorem price_gap {xs : List Nat} (sub : xs.Sublist I.values) (len : xs.length = I.p) :
    (xs.sum < I.B → 2 * I.p * I.D * (xs.map I.price).sum + I.R ≤ 2 * I.p * I.D * I.R) ∧
    (I.B ≤ xs.sum → I.p * I.D * I.R + I.R ≤ I.p * I.D * (xs.map I.price).sum) := by
  obtain ⟨lo, hi⟩ := I.sum_bounds sub
  rw [len] at lo hi
  constructor
  · intro below
    have h := Nat.mul_le_mul_left (I.R * I.p) (show xs.sum + 1 ≤ I.B from below)
    apply Nat.le_of_mul_le_mul_left _ I.hp
    linarith only [hi, h]
  · intro above
    have h := Nat.mul_le_mul_left (I.R * I.p) above
    apply Nat.le_of_mul_le_mul_left _ I.hp
    linarith only [lo, h]

/-- Exactly p reciprocal charges fit precisely below the integer target. -/
theorem price_iff {xs : List Nat} (sub : xs.Sublist I.values) (len : xs.length = I.p) :
    (xs.map I.price).sum ≤ I.R ↔ xs.sum < I.B := by
  obtain ⟨low, high⟩ := I.price_gap sub len
  constructor
  · intro fit
    by_contra bad
    have := high (Nat.le_of_not_gt bad)
    have := Nat.mul_le_mul_left (I.p * I.D) fit
    have := I.R_pos
    omega
  · intro below
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) I.hp) I.D_pos)
    exact Nat.le_trans (Nat.le_add_right _ _) (low below)

end Input
end Near
