import Std

/-!
The Alias Problem. The anchor reduction for reciprocal support charges.

For a positive target, `from_subset_sum` verifies equivalence of SUBSET SUM
to each constructed decision problem, including padding, both binary
choice vectors, overlap and normalization to budget one. The intended
range of the overlap allowance k is 0 through p. Larger k gives the
same inequality as k = p because natural subtraction saturates at zero.

Each support pays once per selected item activated at its upper limit.
Continuous.lean proves that these supports suffice for real deviations.
Membership.lean, Widths.lean and ReductionTime.lean check the complexity arguments.

Arithmetic uses exact integers. Before normalization, multiply costs by
the product of the input values and support charges by D. Division in
`rise` is exact on input values by `reciprocal`. The integer capacity
W+B-1 is equivalent to the strict bound W+B. After normalization the
denominators for costs and charges are scale * D and G respectively.
Sublists select occurrences, so equal values remain available separately.
-/

namespace Anchor

private def product : List Nat → Nat
  | [] => 1
  | x :: xs => x * product xs

private theorem product_pos {xs : List Nat} (hp : ∀ x ∈ xs, 0 < x) : 0 < product xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    exact Nat.mul_pos (hp x (by simp)) (ih fun a h => hp a (by simp [h]))

private theorem member {xs : List Nat} {x : Nat} (h : x ∈ xs) :
    x ≤ xs.sum ∧ x ∣ product xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.sum_cons, product]
    rcases List.mem_cons.mp h with rfl | ha
    · exact ⟨by omega, Nat.dvd_mul_right _ _⟩
    · obtain ⟨le, dvd⟩ := ih ha
      exact ⟨by omega, Nat.dvd_trans dvd (Nat.dvd_mul_left _ _)⟩

private theorem sum_mono {xs ys : List Nat} (h : ys.Sublist xs) : ys.sum ≤ xs.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih | cons_cons _ _ ih => simp only [List.sum_cons]; omega

structure Instance where
  values : List Nat
  positive : ∀ x ∈ values, 0 < x
  B : Nat
  target : 0 < B

namespace Instance
variable (I : Instance)

def W := I.values.sum + 1
def D := I.W * (I.B + 1)
def scale := product I.values
def extra := I.scale * (I.B + 1)
def rise (x : Nat) := I.scale * I.D / x
def gain (ys : List Nat) := (ys.map I.rise).sum
def nominal (xs : List Nat) :=
  (xs.map fun x => I.scale * (I.D + x) - I.rise x).sum

theorem reciprocal {x : Nat} (hx : x ∈ I.values) :
    x * I.rise x = I.scale * I.D ∧ I.W * I.extra = I.scale * I.D := by
  constructor
  · exact Nat.mul_div_cancel' (Nat.dvd_trans (member hx).2 (Nat.dvd_mul_right _ _))
  · unfold extra D
    rw [Nat.mul_left_comm]

private theorem cheaper {x : Nat} (hx : x ∈ I.values) : I.extra ≤ I.rise x := by
  have le : x ≤ I.W := by unfold W; have := (member hx).1; omega
  have eq := I.reciprocal hx
  apply Nat.le_of_mul_le_mul_left _ (I.positive _ hx)
  rw [eq.1, ← eq.2]
  exact Nat.mul_le_mul_right _ le

private theorem full (xs : List Nat) :
    I.nominal xs + I.gain xs = I.scale * (xs.length * I.D + xs.sum) := by
  induction xs with
  | nil => simp [nominal, gain]
  | cons x xs ih =>
    have le : I.rise x ≤ I.scale * I.D := Nat.div_le_self _ _
    simp only [nominal, gain, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [Nat.succ_mul, Nat.mul_add I.scale (xs.length * I.D + I.D),
        Nat.mul_add I.scale (xs.length * I.D), Nat.mul_add I.scale x,
        Nat.mul_add I.scale I.D]
    rw [Nat.mul_add] at ih
    omega

-- Omitting even one original forfeits at least the entire anchor gain.
private theorem omitted {xs ys : List Nat} (hs : ys.Sublist xs) (hx : xs.Sublist I.values) :
    I.gain ys ≤ I.gain xs ∧
    (ys.sum < xs.sum → I.gain ys + I.extra ≤ I.gain xs) := by
  induction hs with
  | slnil => simp
  | cons a h ih =>
    have le := I.cheaper (hx.subset (by simp : a ∈ a :: _))
    have bound := (ih ((List.Sublist.cons a (List.Sublist.refl _)).trans hx)).1
    simp only [gain, List.map_cons, List.sum_cons] at *
    omega
  | cons_cons a h ih =>
    obtain ⟨bound, strict⟩ := ih ((List.Sublist.cons a (List.Sublist.refl _)).trans hx)
    simp only [gain, List.map_cons, List.sum_cons] at *
    omega

-- b selects the anchor. z activates it. ys is the activated sublist of xs.
def allowed (xs : List Nat) (b : Bool) (ys : List Nat) (z : Bool) : Prop :=
  ys.Sublist xs ∧ (z = true → b = true) ∧
  ys.sum + (if z then I.W else 0) < I.W + I.B

def cost (xs ys : List Nat) (z : Bool) :=
  I.nominal xs + I.gain ys + (if z then I.extra else 0)

def value (xs : List Nat) (b : Bool) :=
  I.scale * (xs.length * I.D + xs.sum) +
    (if b = true ∧ xs.sum < I.B then I.extra else 0)

theorem maximum {xs : List Nat} (hx : xs.Sublist I.values) (b : Bool) :
    (∀ ys z, I.allowed xs b ys z → I.cost xs ys z ≤ I.value xs b) ∧
    (∃ ys z, I.allowed xs b ys z ∧ I.cost xs ys z = I.value xs b) := by
  have fits : xs.sum < I.W := Nat.lt_succ_of_le (sum_mono hx)
  constructor
  · intro ys z ha
    obtain ⟨hs, hz, price⟩ := ha
    obtain ⟨le, strict⟩ := I.omitted hs hx
    unfold cost value
    rw [← I.full xs]
    cases z
    · simp only [Bool.false_eq_true, ite_false]; omega
    · have hb := hz rfl
      simp only [ite_true, hb, true_and] at price ⊢
      split <;> omega
  · by_cases h : b = true ∧ xs.sum < I.B
    · refine ⟨xs, true, ⟨List.Sublist.refl _, fun _ => h.1, ?_⟩, ?_⟩
      · simp only [ite_true]; omega
      · simp [cost, value, h, I.full]
    · refine ⟨xs, false, ⟨List.Sublist.refl _, by simp, ?_⟩, ?_⟩
      · simp only [Bool.false_eq_true, ite_false]; omega
      · simp [cost, value, h, I.full]

def threshold (q : Nat) := I.scale * (q * I.D + I.B)

-- At size q+1, taking only originals fails, and the anchor forces exact equality.
theorem threshold_iff {xs : List Nat} (hx : xs.Sublist I.values) (b : Bool)
    (q : Nat) (size : xs.length + (if b then 1 else 0) = q + 1) :
    (∀ ys z, I.allowed xs b ys z → I.cost xs ys z ≤ I.threshold q) ↔
      b = true ∧ xs.length = q ∧ xs.sum = I.B := by
  have equiv : (∀ ys z, I.allowed xs b ys z → I.cost xs ys z ≤ I.threshold q) ↔
      I.value xs b ≤ I.threshold q := by
    obtain ⟨bound, ys, z, ha, eq⟩ := I.maximum hx b
    exact ⟨fun h => eq ▸ h ys z ha, fun h a t good => Nat.le_trans (bound a t good) h⟩
  rw [equiv]
  have hp : 0 < I.scale := product_pos I.positive
  unfold value threshold
  cases b with
  | false =>
    simp at size
    have large : I.D > I.B := by
      have := Nat.le_mul_of_pos_left (I.B + 1) (show I.W > 0 from Nat.succ_pos _)
      unfold D
      omega
    simp only [Bool.false_eq_true, false_and, ite_false, Nat.add_zero, size,
      Nat.succ_mul, Nat.mul_le_mul_left_iff hp]
    rw [iff_false]
    omega
  | true =>
    simp at size
    simp only [size, true_and]
    by_cases h : xs.sum < I.B
    · rw [ite_eq_left h, extra, ← Nat.mul_add, Nat.mul_le_mul_left_iff hp]
      omega
    · rw [ite_eq_right h, Nat.add_zero, Nat.mul_le_mul_left_iff hp]
      omega

-- After eliminating fixed choices, the two feasible families have this same
-- existential test. The sublist relation keeps distinct equal-valued items.
theorem reduced_iff (q : Nat) :
    (∃ xs : List Nat, xs.Sublist I.values ∧ ∃ b : Bool,
      xs.length + (if b then 1 else 0) = q + 1 ∧
      ∀ ys z, I.allowed xs b ys z → I.cost xs ys z ≤ I.threshold q) ↔
    (∃ xs : List Nat, xs.Sublist I.values ∧ xs.length = q ∧ xs.sum = I.B) := by
  constructor
  · rintro ⟨xs, hx, b, size, budget⟩
    exact ⟨xs, hx, ((I.threshold_iff hx b q size).mp budget).2⟩
  · rintro ⟨xs, hx, len, total⟩
    have size : xs.length + (if true then 1 else 0) = q + 1 := by simp [len]
    exact ⟨xs, hx, true, size, (I.threshold_iff hx true q size).mpr ⟨rfl, len, total⟩⟩

-- Normalize the budget to one. Write G = W+B-1. For an original item x
-- its normalized charge is x/G and its deviation is G/x. In the new cost
-- units (scale * D), the deviation numerator is G * rise x.
def G := I.W + I.B - 1

theorem unit_reciprocal {x : Nat} (hx : x ∈ I.values) :
    x * (I.G * I.rise x) = I.G * (I.scale * I.D) ∧
    I.W * (I.G * I.extra) = I.G * (I.scale * I.D) := by
  obtain ⟨a, b⟩ := I.reciprocal hx
  rw [Nat.mul_left_comm x, Nat.mul_left_comm I.W, a, b]
  exact ⟨rfl, rfl⟩

theorem unit_iff (q : Nat) :
    (∃ xs : List Nat, xs.Sublist I.values ∧ ∃ b : Bool,
      xs.length + (if b then 1 else 0) = q + 1 ∧
      ∀ ys : List Nat, ∀ z : Bool, ys.Sublist xs → (z = true → b = true) →
        ys.sum + (if z then I.W else 0) ≤ I.G →
        I.G * I.cost xs ys z ≤ I.G * I.threshold q) ↔
    (∃ xs : List Nat, xs.Sublist I.values ∧ xs.length = q ∧ xs.sum = I.B) := by
  have hp : 0 < I.G := by
    have := I.target
    unfold G W
    omega
  have cap (n : Nat) : n ≤ I.G ↔ n < I.W + I.B := by unfold G W; omega
  rw [← I.reduced_iff q]
  simp only [allowed, Nat.mul_le_mul_left_iff hp, cap, and_imp]

-- A bit per original occurrence, followed by a separate anchor bit.
-- In the coupled family, the overlap counts common occurrences.
private def pick : List Nat → List Bool → List Nat
  | a :: as, t :: ts => if t then a :: pick as ts else pick as ts
  | _, _ => []

private theorem pick_sub (as : List Nat) (bs : List Bool) : (pick as bs).Sublist as := by
  induction as generalizing bs with
  | nil => simp [pick]
  | cons a as ih =>
    cases bs with
    | nil => simp [pick]
    | cons b bs =>
      cases b
      · exact List.Sublist.cons a (ih bs)
      · exact List.Sublist.cons_cons a (ih bs)

private theorem back {as xs : List Nat} (h : xs.Sublist as) :
    ∃ bs : List Bool, bs.length = as.length ∧ pick as bs = xs := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl⟩
  | cons _ _ ih =>
    obtain ⟨bs, len, eq⟩ := ih
    exact ⟨false :: bs, by simp [len], eq⟩
  | cons_cons _ _ ih =>
    obtain ⟨bs, len, eq⟩ := ih
    exact ⟨true :: bs, by simp [len], by simpa [pick] using eq⟩

structure Choice where
  bits : List Bool
  anchor : Bool

def valid (x : Choice) := x.bits.length = I.values.length

def originals (x : Choice) := pick I.values x.bits

def count (x : Choice) := (I.originals x).length + (if x.anchor then 1 else 0)

private def shared : List Bool → List Bool → Nat
  | b :: bs, t :: ts => (if b && t then 1 else 0) + shared bs ts
  | _, _ => 0

def overlap (x y : Choice) :=
  shared x.bits y.bits + (if x.anchor && y.anchor then 1 else 0)

private theorem shared_self (as : List Nat) (bs : List Bool) (h : bs.length = as.length) :
    shared bs bs = (pick as bs).length := by
  induction as generalizing bs with
  | nil => simp at h; simp [h, shared, pick]
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp at h
      cases b <;> simp [shared, pick, ih bs h, Nat.add_comm]

private theorem overlap_self {y : Choice} (hy : I.valid y) : overlap y y = I.count y := by
  unfold overlap count originals
  rw [shared_self I.values y.bits hy]
  simp

private def zero := Choice.mk (List.replicate I.values.length false) false

private theorem zero_ok (y : Choice) :
    I.valid I.zero ∧ I.count I.zero = 0 ∧ overlap I.zero y = 0 := by
  have f (as : List Nat) : pick as (List.replicate as.length false) = [] := by
    induction as with
    | nil => rfl
    | cons _ _ ih => simpa [List.replicate_succ, pick] using ih
  have g (n : Nat) (bs : List Bool) : shared (List.replicate n false) bs = 0 := by
    induction n generalizing bs with
    | zero => rfl
    | succ n ih =>
      cases bs <;> simp [List.replicate_succ, shared, ih]
  simp [valid, count, originals, overlap, zero, f, g]

-- Here a fixed item costs fee / scale before normalization. After normalization,
-- multiply its numerator by G and use the common cost denominator scale * D.
def passes (q fee : Nat) (x y : Choice) : Prop :=
  ∀ ys : List Nat, ∀ z : Bool, ys.Sublist (I.originals y) → (z = true → y.anchor = true) →
    ys.sum + (if z then I.W else 0) ≤ I.G →
    I.G * (I.count x * fee + I.cost (I.originals y) ys z) ≤ I.G * I.threshold q

def single (q : Nat) (x y : Choice) : Prop :=
  I.valid x ∧ I.valid y ∧ I.count x + I.count y = q + 1 ∧ overlap x y = 0

def coupled (q k : Nat) (x y : Choice) : Prop :=
  I.valid x ∧ I.valid y ∧ I.count x = q + 1 ∧ I.count y = q + 1 ∧ q + 1 - k ≤ overlap x y

-- Each feasible family projects to exactly the required uncertain selections
-- at the decision threshold, with a zero-cost fixed vector available for each.
private theorem lift_iff (q fee : Nat) (F : Choice → Choice → Prop)
    (elim : ∀ x y, F x y → I.passes q fee x y → I.count y = q + 1)
    (lift : ∀ y, I.valid y → I.count y = q + 1 → ∃ x, F x y ∧ I.count x * fee = 0) :
    (∃ x y, F x y ∧ I.passes q fee x y) ↔
    (∃ xs : List Nat, xs.Sublist I.values ∧ xs.length = q ∧ xs.sum = I.B) := by
  rw [← I.unit_iff q]
  constructor
  · rintro ⟨x, y, feasible, ok⟩
    refine ⟨I.originals y, pick_sub _ _, y.anchor, elim x y feasible ok, ?_⟩
    intro ys z hs hz cap
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) (ok ys z hs hz cap)
  · rintro ⟨xs, hx, b, size, budget⟩
    obtain ⟨bits, len, eq⟩ := back hx
    let y := Choice.mk bits b
    have read : I.originals y = xs := eq
    have n : I.count y = q + 1 := by unfold count; rw [read]; exact size
    obtain ⟨x, feasible, free⟩ := lift y len n
    refine ⟨x, y, feasible, ?_⟩
    unfold passes
    rw [read, free]
    simpa only [Nat.zero_add] using budget

-- The single family sets every fixed price to T + 1 before normalization.
def fixed (q : Nat) := I.threshold q + I.scale

theorem single_iff (q : Nat) :
    (∃ x y, I.single q x y ∧ I.passes q (I.fixed q) x y) ↔
    (∃ xs : List Nat, xs.Sublist I.values ∧ xs.length = q ∧ xs.sum = I.B) := by
  apply I.lift_iff
  · rintro x y ⟨_, _, size, _⟩ ok
    have hg : 0 < I.G := by unfold G W; have := I.target; omega
    have bound := (Nat.mul_le_mul_left_iff hg).mp (ok [] false (by simp) (by simp) (by simp))
    have x0 : I.count x = 0 := by
      apply Classical.byContradiction
      intro ne
      have large := Nat.le_mul_of_pos_left (I.fixed q) (Nat.pos_of_ne_zero ne)
      have hp : 0 < I.scale := product_pos I.positive
      unfold fixed at large bound
      omega
    omega
  · intro y valid size
    obtain ⟨v, n, o⟩ := I.zero_ok y
    exact ⟨I.zero, ⟨v, valid, by omega, o⟩, by rw [n, Nat.zero_mul]⟩

-- The coupled family pays zero for every fixed item. Taking x = y
-- achieves full overlap, so this argument includes k = 0.
theorem coupled_iff (q k : Nat) :
    (∃ x y, I.coupled q k x y ∧ I.passes q 0 x y) ↔
    (∃ xs : List Nat, xs.Sublist I.values ∧ xs.length = q ∧ xs.sum = I.B) := by
  apply I.lift_iff
  · rintro _ _ ⟨_, _, _, size, _⟩ _
    exact size
  · intro y valid size
    exact ⟨y, ⟨valid, valid, size, size, by rw [I.overlap_self valid, size]; omega⟩, Nat.mul_zero _⟩

end Instance

-- Pad a SUBSET SUM input by adding one to each value and appending as many
-- ones as there are values. The target rises by that same count.
def padded (vs : List Nat) (t : Nat) (ht : 0 < t) : Instance where
  values := vs.map Nat.succ ++ List.replicate vs.length 1
  positive := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
      exact Nat.succ_pos _
    · have : x = 1 := (List.mem_replicate.mp h).2
      omega
  B := t + vs.length
  target := by omega

private theorem pad_sum (xs : List Nat) (n : Nat) :
    (xs.map Nat.succ ++ List.replicate n 1).sum = xs.sum + xs.length + n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.cons_append, List.sum_cons, ih, List.length_cons]
    omega

theorem pad_iff (vs : List Nat) (t : Nat) (ht : 0 < t) :
    (∃ xs : List Nat, xs.Sublist (padded vs t ht).values ∧ xs.length = vs.length ∧
      xs.sum = (padded vs t ht).B) ↔
    (∃ ys : List Nat, ys.Sublist vs ∧ ys.sum = t) := by
  simp only [padded]
  constructor
  · rintro ⟨xs, hx, len, total⟩
    obtain ⟨as, bs, rfl, ha, hb⟩ := List.sublist_append_iff.mp hx
    obtain ⟨ys, hy, rfl⟩ := List.sublist_map_iff.mp ha
    obtain ⟨n, _, rfl⟩ := List.sublist_replicate_iff.mp hb
    rw [pad_sum] at total
    simp at len
    exact ⟨ys, hy, by omega⟩
  · rintro ⟨ys, hy, eq⟩
    have le := hy.length_le
    refine ⟨ys.map Nat.succ ++ List.replicate (vs.length - ys.length) 1,
      (hy.map Nat.succ).append (by simp), ?_, ?_⟩
    · simp; omega
    · rw [pad_sum]; omega

-- The two normalized support decisions agree with the original input.
theorem from_subset_sum (vs : List Nat) (t : Nat) (ht : 0 < t) (k : Nat) :
    let I := padded vs t ht
    let q := vs.length
    let yes := ∃ ys : List Nat, ys.Sublist vs ∧ ys.sum = t
    ((∃ x y, I.single q x y ∧ I.passes q (I.fixed q) x y) ↔ yes) ∧
    ((∃ x y, I.coupled q k x y ∧ I.passes q 0 x y) ↔ yes) := by
  exact ⟨(Instance.single_iff _ _).trans (pad_iff vs t ht),
         (Instance.coupled_iff _ _ _).trans (pad_iff vs t ht)⟩

end Anchor

#print axioms Anchor.Instance.reciprocal
#print axioms Anchor.Instance.maximum
#print axioms Anchor.Instance.threshold_iff
#print axioms Anchor.Instance.reduced_iff
#print axioms Anchor.Instance.unit_reciprocal
#print axioms Anchor.Instance.unit_iff
#print axioms Anchor.Instance.single_iff
#print axioms Anchor.Instance.coupled_iff
#print axioms Anchor.pad_iff
#print axioms Anchor.from_subset_sum
