import SweepEvents
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-!
The list of positive switch times drives a scan. Each snapshot records
the selected set after all strict exchanges at that time. The best snapshot
optimizes the threshold objective over all equal-size sets and real times.
-/
namespace Sweep.Events

open scoped Classical
noncomputable section
variable {n : ℕ} {w : Fin n → Curve} {p : ℕ}
variable {s q v : Finset (Fin n)} {l t u : ℝ}

/-- A top set exists even for empty input or a tie at the cutoff. -/
theorem choose_top (f : Fin n → ℝ) (size : p ≤ n) :
    ∃ s : Finset (Fin n), s.card = p ∧ ∀ i ∈ s, ∀ j ∉ s, f j ≤ f i := by
  obtain ⟨s, hs, best⟩ := (Finset.univ.powersetCard p).exists_max_image
    (fun z => z.sum f) (Finset.powersetCard_nonempty.mpr (by simpa using size))
  have eq := (Finset.mem_powersetCard.mp hs).2
  refine ⟨s, eq, ?_⟩
  intro i hi j hj
  have out : j ∉ s.erase i := fun h => hj (Finset.mem_erase.mp h).2
  have alt := best (insert j (s.erase i)) (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_insert_of_notMem out, Finset.card_erase_of_mem hi]
    have := Finset.card_pos.mpr ⟨i, hi⟩
    omega⟩)
  rw [Finset.sum_insert out] at alt
  linarith [Finset.sum_erase_add s f hi]

theorem top_sum (f : Fin n → ℝ) (best : ∀ i ∈ s, ∀ j ∉ s, f j ≤ f i)
    (size : q.card = s.card) : q.sum f ≤ s.sum f := by
  by_cases nonempty : (q \ s).Nonempty
  · obtain ⟨j, hj, maxj⟩ := (q \ s).exists_max_image f nonempty
    have high : (q \ s).sum f ≤ ∑ _i ∈ q \ s, f j := Finset.sum_le_sum maxj
    have low : (∑ _i ∈ s \ q, f j) ≤ (s \ q).sum f :=
      Finset.sum_le_sum (fun i hi => best _ (Finset.mem_sdiff.mp hi).1 _ (Finset.mem_sdiff.mp hj).2)
    rw [Finset.sum_const, Finset.card_sdiff_comm size, ← Finset.sum_const] at high
    rw [← Finset.sum_inter_add_sum_sdiff q s, ← Finset.sum_inter_add_sum_sdiff s q,
      Finset.inter_comm q s]
    exact add_le_add le_rfl (high.trans low)
  · exact le_of_eq (congrArg (fun z : Finset (Fin n) => z.sum f)
      (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.not_nonempty_iff_eq_empty.mp nonempty)) size.ge))

def obj (w : Fin n → Curve) (a : ℕ) (s : Finset (Fin n)) (t : ℝ) :=
  (∑ i ∈ s, weight (w i) t) - a * t

theorem ranked_obj (a : ℕ) (rank : ranked w s t) (size : q.card = s.card) :
    obj w a q t ≤ obj w a s t :=
  sub_le_sub (top_sum (fun i => weight (w i) t) rank size) le_rfl

private theorem affine (a : ℕ) (s : Finset (Fin n)) (h : ∀ i, clear (w i) l t)
    (left : l ≤ u) (right : u ≤ t) :
    obj w a s t = obj w a s u +
      (((s.filter fun i => rising (w i) t).card : ℝ) - a) * (t - u) := by
  have sum : (∑ i ∈ s, weight (w i) t) =
      ∑ i ∈ s, (weight (w i) u + if rising (w i) t then t - u else 0) :=
    Finset.sum_congr rfl (fun i _ => between (h i) left right)
  unfold obj
  rw [sum, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  linarith

theorem endpoints (a : ℕ) (s : Finset (Fin n)) (h : ∀ i, clear (w i) l t)
    (left : l ≤ u) (right : u ≤ t) :
    obj w a s u ≤ max (obj w a s l) (obj w a s t) := by
  let m : ℝ := ((s.filter fun i => rising (w i) t).card : ℝ) - a
  have atU : obj w a s t = obj w a s u + m * (t-u) := affine a s h left right
  have atL : obj w a s t = obj w a s l + m * (t-l) := affine a s h le_rfl (left.trans right)
  rcases le_total 0 m with pos | neg
  · exact le_max_of_le_right (by linarith [mul_nonneg pos (sub_nonneg.mpr right)])
  · exact le_max_of_le_left (by linarith [mul_nonpos_of_nonpos_of_nonneg neg (sub_nonneg.mpr left)])

def switches (w : Fin n → Curve) : List ℝ :=
  (((Finset.univ.image fun i => start (w i)) ∪
    (Finset.univ.image fun i => stop (w i))).filter fun t => 0 < t).sort (· ≤ ·)

theorem switch_bound (w : Fin n → Curve) : (switches w).length ≤ 2*n := by
  rw [switches, Finset.length_sort, two_mul]
  refine (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans ?_)
  simpa only [Finset.card_fin] using Nat.add_le_add
    (Finset.card_image_le (s := Finset.univ) (f := fun i => start (w i)))
    (Finset.card_image_le (s := Finset.univ) (f := fun i => stop (w i)))

def covers (w : Fin n → Curve) (l : ℝ) (ts : List ℝ) : Prop :=
  ∀ i, (l < start (w i) → start (w i) ∈ ts) ∧ (l < stop (w i) → stop (w i) ∈ ts)

theorem schedule (w : Fin n → Curve) :
    (0 :: switches w).Pairwise (· ≤ ·) ∧ covers w 0 (switches w) := by
  unfold switches
  refine ⟨List.pairwise_cons.mpr ⟨?_, Finset.pairwise_sort _ _⟩, ?_⟩
  · intro u hu
    exact (Finset.mem_filter.mp ((Finset.mem_sort _).mp hu)).2.le
  · intro i
    constructor <;> intro h <;> apply (Finset.mem_sort _).mpr <;> apply Finset.mem_filter.mpr
    · exact ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)), h⟩
    · exact ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)), h⟩

/-- A mathematical run records the selected set at each event. -/
inductive Scan (w : Fin n → Curve) :
    Finset (Fin n) → ℝ → List ℝ → List (Fin n) → List (Finset (Fin n) × ℝ) → Prop where
  | last {s : Finset (Fin n)} {l : ℝ} : ranked w s l → (∀ i, stop (w i) ≤ l) →
      Scan w s l [] [] [(s,l)]
  | next {s q : Finset (Fin n)} {l t : ℝ} {ts : List ℝ} {es ds : List (Fin n)}
      {log : List (Finset (Fin n) × ℝ)} :
      ranked w s l → l ≤ t → (∀ i, clear (w i) l t) →
      Trace w s t es q t → Scan w q t ts ds log →
      Scan w s l (t :: ts) (es ++ ds) ((s,l) :: log)

variable {ts : List ℝ} {es : List (Fin n)} {log : List (Finset (Fin n) × ℝ)}

theorem scan_exists (rank : ranked w s l) (pos : 0 ≤ l)
    (ordered : (l :: ts).Pairwise (· ≤ ·)) (cv : covers w l ts) :
    ∃ es log, Scan w s l ts es log := by
  induction ts generalizing l s with
  | nil =>
    refine ⟨_, _, .last rank ?_⟩
    intro i
    exact le_of_not_gt (fun h => List.not_mem_nil ((cv i).2 h))
  | cons t ts ih =>
    obtain ⟨prior,rest⟩ := List.pairwise_cons.mp ordered
    have lt := prior t (by simp)
    have sep (a : ℝ) (e : l < a → a ∈ t :: ts) : a ≤ l ∨ t ≤ a := by
      rcases le_or_gt a l with h | h
      · exact Or.inl h
      rcases List.mem_cons.mp (e h) with rfl | ha
      · exact Or.inr le_rfl
      · exact Or.inr ((List.pairwise_cons.mp rest).1 a ha)
    have cell : ∀ i, clear (w i) l t := fun i =>
      ⟨pos, Or.inr ⟨sep _ (cv i).1, sep _ (cv i).2⟩⟩
    have nextCover : covers w t ts := by
      intro i
      constructor
      · intro h
        exact (List.mem_cons.mp ((cv i).1 (lt.trans_lt h))).resolve_left h.ne'
      · intro h
        exact (List.mem_cons.mp ((cv i).2 (lt.trans_lt h))).resolve_left h.ne'
    obtain ⟨es,q,tr,good⟩ := finish (.done s t) (advance rank lt cell)
    obtain ⟨ds,log,run⟩ := ih good (pos.trans lt) rest nextCover
    exact ⟨_, _, .next rank lt cell tr run⟩

theorem Scan.trace (run : Scan w s l ts es log) : ∃ q u, Trace w s l es q u := by
  induction run with
  | last _ _ => exact ⟨_, _, .done _ _⟩
  | next rank lt cell tr _ ih =>
    obtain ⟨_,_,tail⟩ := ih
    exact ⟨_, _, .wait rank lt cell (tr.append tail)⟩

theorem Scan.cost (run : Scan w s l ts es log) :
    es.Nodup ∧ es.length ≤ n ∧ log.length = ts.length + 1 := by
  obtain ⟨_,_,path⟩ := run.trace
  refine ⟨path.distinct, swap_bound path, ?_⟩
  clear path
  induction run with
  | last => rfl
  | next _ _ _ _ _ ih => simp [ih]

theorem Scan.best (a : ℕ) (run : Scan w s l ts es log) :
    ∃ q u, (q,u) ∈ log ∧ l ≤ u ∧ q.card = s.card ∧ ranked w q u ∧
      ∀ v : Finset (Fin n), v.card = s.card → ∀ r, l ≤ r → obj w a v r ≤ obj w a q u := by
  induction run with
  | @last s l rank done =>
    refine ⟨s, l, by simp, le_rfl, rfl, rank, ?_⟩
    intro v card r lr
    apply le_trans _ (ranked_obj a rank card)
    have flat (i) : weight (w i) r = weight (w i) l := by
      have ended := done i
      unfold stop at ended
      unfold weight
      grind
    unfold obj
    simp only [flat]
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left lr (Nat.cast_nonneg a))
  | @next s q l t ts es ds log rank lt cell tr _ ih =>
    obtain ⟨v,u,seen,tu,size,good,high⟩ := ih
    have eq := (tr.invariant (advance rank lt cell)).1
    have bound (b : Finset (Fin n)) (hb : b.card = s.card) (r : ℝ) (hr : l ≤ r) :
        obj w a b r ≤ max (obj w a s l) (obj w a v u) := by
      rcases le_total t r with tr' | rt
      · exact le_max_of_le_right (high b (hb.trans eq.symm) r tr')
      · exact (endpoints a b cell hr rt).trans
          (max_le_max (ranked_obj a rank hb) (high b (hb.trans eq.symm) t le_rfl))
    rcases le_total (obj w a s l) (obj w a v u) with he | he
    · refine ⟨v, u, List.mem_cons_of_mem _ seen, lt.trans tu, size.trans eq, good, ?_⟩
      exact fun b hb r hr => (bound b hb r hr).trans (max_le he le_rfl)
    · refine ⟨s, l, List.mem_cons_self, le_rfl, rfl, rank, ?_⟩
      exact fun b hb r hr => (bound b hb r hr).trans (max_le le_rfl he)

theorem run_exists (w : Fin n → Curve) (size : p ≤ n) :
    ∃ s es log, s.card = p ∧ Scan w s 0 (switches w) es log := by
  obtain ⟨s,c,r⟩ := choose_top (fun i => weight (w i) 0) size
  obtain ⟨es,log,run⟩ := scan_exists (w := w) r le_rfl (schedule w).1 (schedule w).2
  exact ⟨s, es, log, c, run⟩

end
end Sweep.Events
