import DyadicBounds

/- Correctness of the second reduction. Only sublists are used, so repeated
   source values can be selected and perturbed independently. -/
namespace Near.Input

open Selection

private theorem pick_sub (rs : List Row) (y : List Bool) : (pick rs y).Sublist rs := by
  induction rs generalizing y with
  | nil => exact List.nil_sublist _
  | cons r rs ih =>
    cases y with
    | nil => exact List.nil_sublist _
    | cons b y =>
      cases b
      · exact (ih y).cons r
      · exact (ih y).cons_cons r

private theorem masks {rs ys : List Row} (h : ys.Sublist rs) :
    ∃ z y, z.length = rs.length ∧ y.length = rs.length ∧ pick rs z = [] ∧ pick rs y = ys ∧
      both z y = 0 ∧ both y y = ys.length := by
  induction h with
  | slnil => exact ⟨[], [], rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons r _ ih =>
    obtain ⟨z, y, lz, ly, ez, ey, bz, byy⟩ := ih
    exact ⟨false :: z, false :: y, congrArg Nat.succ lz, congrArg Nat.succ ly, ez, ey, bz, byy⟩
  | cons_cons r _ ih =>
    obtain ⟨z, y, lz, ly, ez, ey, bz, byy⟩ := ih
    exact ⟨false :: z, true :: y, congrArg Nat.succ lz, congrArg Nat.succ ly, ez,
      congrArg (List.cons r) ey, bz, congrArg Nat.succ byy⟩

private theorem missing {xs ys : List Nat} (f : Nat → Nat) (h : ys.Sublist xs) (ne : ys ≠ xs) :
    ∃ v ∈ xs, (ys.map f).sum + f v ≤ (xs.map f).sum := by
  have mono {as bs : List Nat} (sub : as.Sublist bs) : (as.map f).sum ≤ (bs.map f).sum := by
    induction sub with
    | slnil => exact Nat.le_refl _
    | cons x _ ih => exact ih.trans (Nat.le_add_left _ (f x))
    | cons_cons x _ ih => exact Nat.add_le_add_left ih (f x)
  induction h with
  | slnil => contradiction
  | cons x h _ =>
    exact ⟨x, by simp, by rw [Nat.add_comm]; exact Nat.add_le_add_left (mono h) _⟩
  | cons_cons x h ih =>
    obtain ⟨v, hv, b⟩ := ih (fun eq => ne (congrArg (List.cons x) eq))
    refine ⟨v, List.mem_cons_of_mem _ hv, ?_⟩
    rw [List.map_cons, List.sum_cons, Nat.add_assoc]
    exact Nat.add_le_add_left b _

variable (I : Input)

private theorem fixed_total : I.p * I.F = I.p * I.p * I.D + I.p * I.D := by
  unfold F
  ring

private theorem threshold_lt : I.T < I.p * I.F := by
  have h := Nat.mul_le_mul_left I.J (show I.B + 1 ≤ I.U from I.B_lt_W.trans_le I.W_le_U)
  rw [Nat.mul_succ] at h
  have hD : I.J * I.U ≤ I.p * I.D := Nat.le_mul_of_pos_left _ I.hp
  rw [T, I.fixed_total]
  have := I.J_pos
  omega

private theorem full_sum {xs : List Nat} (sub : xs.Sublist I.values) :
    (xs.map I.m).sum + (xs.map I.g).sum = xs.length * I.F + I.J * xs.sum := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
    have hv : I.m v + I.g v = I.F + I.J * v := I.full_cost (sub.subset (by simp))
    have ht := ih (((List.Sublist.refl vs).cons v).trans sub)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.mul_add]
    omega

/-- n is the number of fixed choices in the single family. The coupled
    family has n = 0 after cancelling the common fixed cost. -/
private def safe (n : Nat) (xs : List Nat) : Prop :=
  ∀ ys : List Nat, ys.Sublist xs → (ys.map I.price).sum ≤ I.R →
    n * I.F + (xs.map I.m).sum + (ys.map I.g).sum ≤ I.T

private theorem decision_cost {n : Nat} {xs : List Nat}
    (sub : xs.Sublist I.values) (len : n + xs.length = I.p) :
    I.safe n xs ↔ xs.length = I.p ∧ xs.sum = I.B := by
  have full := I.full_sum sub
  have pf := I.fixed_total
  constructor
  · intro ok
    -- Hitting every uncertain row would cost at least pF.
    have no : ¬ (xs.map I.price).sum ≤ I.R := by
      intro fits
      have paid := ok xs (List.Sublist.refl _) fits
      have amount := congrArg (· * I.F) len
      rw [Nat.add_mul] at amount
      have := I.threshold_lt
      omega
    have eq : xs.length = I.p := by
      by_contra h
      exact no (I.price_short sub (by omega))
    have ge : I.B ≤ xs.sum := Nat.le_of_not_lt (fun h => no ((I.price_iff sub eq).mpr h))
    refine ⟨eq, Nat.le_antisymm ?_ ge⟩
    by_contra bad
    have jump := Nat.mul_le_mul_left I.J (show I.B + 1 ≤ xs.sum from Nat.lt_of_not_ge bad)
    rw [Nat.mul_succ] at jump
    rw [eq] at full
    -- At S > B, hitting every row except the first already exceeds T.
    cases xs with
    | nil => simp at eq; exact I.hp.ne eq
    | cons v vs =>
      have tail := (List.Sublist.refl vs).cons v
      have test := ok vs tail (I.price_short (tail.trans sub) eq.le)
      have upper := I.g_upper (v := v) (sub.subset (by simp))
      rw [List.map_cons (f := I.g), List.sum_cons (a := I.g v)] at full
      unfold T at test
      omega
  · rintro ⟨eq, sum⟩ ys h fits
    -- At S = B, every affordable attack must miss at least one gain.
    have ne : ys ≠ xs := by
      rintro rfl
      exact (Nat.ne_of_lt ((I.price_iff sub eq).mp fits)) sum
    obtain ⟨v, hv, gap⟩ := missing I.g h ne
    have lower := I.g_lower (sub.subset hv)
    rw [eq, sum] at full
    rw [show n = 0 by omega, Nat.zero_mul, T]
    omega

private theorem passes_iff {c : Bool} {x y : List Bool} {xs : List Nat} {n : Nat}
    (hy : pick (I.data c).rows y = xs.map I.row)
    (hx : (pick (I.data c).rows x).length = n + (if c then I.p else 0)) :
    passes (I.data c) x y ↔ I.safe n xs := by
  have sub : (pick (I.data c).rows x).Sublist (I.values.map I.row) := pick_sub _ _
  obtain ⟨ws, _, eq⟩ := List.sublist_map_iff.mp sub
  rw [eq, List.length_map] at hx
  have fixed : ((pick (I.data c).rows x).map Row.fixed).sum =
      n * I.F + (if c then I.p * I.F else 0) := by
    rw [eq, List.map_map]
    change (ws.map fun _ => I.F).sum = _
    rw [List.map_const', List.sum_replicate_nat, hx, Nat.add_mul]
    cases c <;> simp
  have base_eq : base (I.data c) x y =
      n * I.F + (if c then I.p * I.F else 0) + (xs.map I.m).sum := by
    rw [base, fixed, hy, List.map_map]
    rfl
  have hits_eq : hits (I.data c) y = xs.map I.item := by
    rw [hits, hy, List.map_map]
    rfl
  unfold passes
  rw [hits_eq, base_eq]
  constructor
  · intro pass ys h fits
    have test := pass (ys.map I.item) (h.map _) (by
      rw [Prefix.price, List.map_map]
      exact fits)
    rw [Prefix.reward, List.map_map] at test
    change n * I.F + (if c then I.p * I.F else 0) + (xs.map I.m).sum + (ys.map I.g).sum ≤
      I.T + (if c then I.p * I.F else 0) at test
    omega
  · intro ok zs h fits
    obtain ⟨ys, sub, rfl⟩ := List.sublist_map_iff.mp h
    rw [Prefix.price, List.map_map] at fits
    have test := ok ys sub fits
    rw [Prefix.reward, List.map_map]
    change n * I.F + (if c then I.p * I.F else 0) + (xs.map I.m).sum + (ys.map I.g).sum ≤
      I.T + (if c then I.p * I.F else 0)
    omega

theorem decision_iff (c : Bool) :
    (∃ x y, feasible c (I.data c) x y ∧ passes (I.data c) x y) ↔
    ∃ xs : List Nat, xs.Sublist I.values ∧ xs.length = I.p ∧ xs.sum = I.B := by
  constructor
  · rintro ⟨x, y, feasible, ok⟩
    have sub : (pick (I.data c).rows y).Sublist (I.values.map I.row) := pick_sub _ _
    obtain ⟨xs, part, eq⟩ := List.sublist_map_iff.mp sub
    refine ⟨xs, part, ?_⟩
    have plan := feasible.2.2
    rw [eq, List.length_map] at plan
    cases c
    · apply (I.decision_cost part plan.1).mp
      exact (I.passes_iff eq (Nat.add_zero _).symm).mp ok
    · apply (I.decision_cost (n := 0) part (by rw [Nat.zero_add]; exact plan.2.1)).mp
      exact (I.passes_iff eq (by rw [Nat.zero_add]; exact plan.1)).mp ok
  · rintro ⟨xs, part, len, sum⟩
    obtain ⟨z, y, lz, ly, ez, ey, bz, byy⟩ := masks (part.map I.row)
    have safe := (I.decision_cost (n := 0) part (by rw [Nat.zero_add, len])).mpr ⟨len, sum⟩
    have ly' : (pick (I.values.map I.row) y).length = I.p := by rw [ey, List.length_map, len]
    cases c
    · refine ⟨z, y, ⟨lz, ly, ?_, bz⟩, ?_⟩
      · change (pick (I.values.map I.row) z).length + (pick (I.values.map I.row) y).length = I.p
        rw [ez, ly', List.length_nil, Nat.zero_add]
      · exact (I.passes_iff (c := false) ey (congrArg List.length ez)).mpr safe
    · refine ⟨y, y, ⟨ly, ly, ly', ly', ?_⟩, ?_⟩
      · rw [byy, List.length_map, len]
        exact Nat.sub_le _ _
      · exact (I.passes_iff (c := true) ey (by rw [Nat.zero_add]; exact ly')).mpr safe

end Near.Input
