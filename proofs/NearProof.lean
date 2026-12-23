import DyadicBounds
import NearInput
import Continuous
import Mathlib.Tactic.Linarith

/- The denominator is a power of two. Spell out the relation between the
   integer distance checks and the strict real inequalities in the paper. -/
namespace Near

open Anchor Selection

theorem source_iff (vs : List Nat) (t : Nat) :
    (∃ xs : List Nat, xs.Sublist (source vs t).values ∧ xs.length = (source vs t).p ∧
      xs.sum = (source vs t).B) ↔ ∃ ys : List Nat, ys.Sublist vs ∧ ys.sum = t := by
  unfold source
  split
  next h =>
    split
    · exact pad_iff vs t h
    · apply (pad_iff [2] 1 (by decide)).trans
      constructor
      · rintro ⟨xs, sub, e⟩
        rcases List.sublist_cons_iff.mp sub with zero | ⟨ys, rfl, hy⟩
        · simp_all
        · simp at e; omega
      · rintro ⟨xs, sub, rfl⟩
        have b {l r : List Nat} (s : l.Sublist r) : l.sum ≤ r.sum := by
          induction s with
          | slnil => exact Nat.le_refl _
          | cons _ _ ih | cons_cons _ _ ih => simp only [List.sum_cons]; omega
        have := b sub
        omega
  next =>
    exact (pad_iff [2] 2 (by decide)).trans
      (iff_of_true ⟨[2], List.Sublist.refl _, rfl⟩ ⟨[], List.nil_sublist _, by simp; omega⟩)

theorem power_iff (d : Nat) : d = 2 ^ (d - 1).size ↔ ∃ e : Nat, d = 2 ^ e := by
  constructor
  · exact fun h => ⟨_, h⟩
  rintro ⟨e, rfl⟩
  have eq : (2 ^ e - 1 : Nat).size = e := by
    have lt := Nat.lt_size_self (2 ^ e - 1)
    have h := Nat.two_pow_pos e
    have le := Nat.size_le.mpr (show (2 ^ e - 1 : Nat) < 2 ^ e by omega)
    by_contra ne
    have r := Nat.pow_lt_pow_right (show 1 < 2 by decide)
      (show (2 ^ e - 1 : Nat).size < e from by omega)
    omega
  rw [eq]

theorem dyadic (I : Input) : ∃ e : Nat, I.D = 2 ^ e := by
  unfold Input.D Input.J Input.N Input.U Input.W
  rw [show 16 = 2 ^ 4 from rfl, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  exact ⟨_, rfl⟩

theorem restricted_data (I : Input) (c : Bool) : restriction (I.data c) := by
  refine ⟨(power_iff I.D).mpr (dyadic I), I.hp, ?_, ?_⟩
  · have := Nat.mul_pos (Nat.mul_pos I.hp I.hp) I.D_pos
    simp only [Input.data, Input.T]
    omega
  · intro i mem
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem
    have h := I.close hv
    simp only [near, Input.data, Input.row, Input.item, Input.F, List.length_map]
    exact ⟨trivial, h⟩

theorem distance (x y d n : Nat) (hd : 0 < d) :
    (x - y * d + (y * d - x)) * 2 ^ n < d ↔
      |(x : ℝ) / d - (y : ℝ)| < 1 / (2 : ℝ) ^ n := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) _
  rw [div_sub' hd'.ne', mul_comm (d : ℝ) (y : ℝ), abs_div, abs_of_pos hd', div_lt_div_iff₀ hd' hp, one_mul]
  have cast : ((x - y * d + (y * d - x) : Nat) : ℝ) = |(x : ℝ) - (y : ℝ) * d| := by
    rcases Nat.le_total (y * d) x with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, Nat.cast_mul,
          abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, Nat.cast_mul,
          abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)), neg_sub]
  rw [← cast]
  exact_mod_cast Iff.rfl

theorem near_real {a : Data} (hw : well a) (i : Row) :
    near a i ↔ (i.fixed : ℝ) / a.costDen = (a.p : ℝ) + 1 ∧
      0 < (i.nominal : ℝ) / a.costDen ∧
      |(i.nominal : ℝ) / a.costDen - 1| < 1 / (2 : ℝ) ^ a.rows.length ∧
      |deviation a.costDen i - (a.p : ℝ)| < 1 / (2 : ℝ) ^ a.rows.length := by
  have h := hw.2.2.2.1
  have hd : (0 : ℝ) < a.costDen := Nat.cast_pos.mpr h
  have eq := distance i.nominal 1 _ a.rows.length h
  rw [Nat.one_mul, Nat.cast_one] at eq
  unfold near deviation
  rw [eq, distance _ _ _ _ h, div_eq_iff hd.ne', div_pos_iff_of_pos_right hd]
  simp only [Nat.cast_pos, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_inj]

end Near
