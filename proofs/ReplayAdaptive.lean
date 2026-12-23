import Replay
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- An exact strategy for shared-loss replay must name the cheapest
   intervention and both measured answers, or certify agreement.
   Calls are counted along the branch determined by the observer. -/

namespace Replay

variable {D I Y : Type}

structure Finding (D I Y : Type) where
  left : I
  right : I
  loss : Mask D
  first : Y
  second : Y

abbrev Verdict (D I Y : Type) := Option (Finding D I Y)

inductive Strategy (D I Y : Type) where
  | stop (out : Verdict D I Y)
  | query (v : Mask D) (next : Y → Strategy D I Y)

namespace Strategy

def calls (g : Mask D → Y) : Strategy D I Y → List (Mask D)
  | .stop _ => []
  | .query v next => v :: calls g (next (g v))

def answer (g : Mask D → Y) : Strategy D I Y → Verdict D I Y
  | .stop out => out
  | .query v next => answer g (next (g v))

/-- Even an adaptive tree follows the same branch if every reply on
    its actual run is unchanged. -/
theorem unchanged (a : Strategy D I Y) {g h : Mask D → Y}
    (eq : ∀ v ∈ a.calls g, g v = h v) :
    a.calls g = a.calls h ∧ a.answer g = a.answer h := by
  induction a with
  | stop _ => exact ⟨rfl,rfl⟩
  | query v next ih =>
    have hv := eq v (by simp [calls])
    have ht := ih (g v) (fun w hw => eq w (by simp [calls, hw]))
    simp only [calls, answer, ← hv, ht.1, ht.2, and_self]

/-- Query the given masks in order and write the answers into a table.
    Entries not queried retain their initial values. -/
noncomputable def survey (decode : (Mask D → Y) → Verdict D I Y) :
    List (Mask D) → (Mask D → Y) → Strategy D I Y
  | [], init => .stop (decode init)
  | v :: vs, init => by
      classical
      exact .query v fun y => survey decode vs (fun w => if w = v then y else init w)

theorem survey_spec (decode : (Mask D → Y) → Verdict D I Y)
    (vs : List (Mask D)) (init g : Mask D → Y) :
    (survey decode vs init).calls g = vs ∧
    ∃ h, (survey decode vs init).answer g = decode h ∧
      (∀ v ∈ vs, h v = g v) ∧ (∀ v ∉ vs, h v = init v) := by
  classical
  induction vs generalizing init with
  | nil => exact ⟨rfl,init,rfl,by simp,fun _ _ => rfl⟩
  | cons v vs ih =>
    obtain ⟨seq,h,out,got,left⟩ := ih (fun w => if w = v then g v else init w)
    simp only [survey, calls, answer]
    refine ⟨congrArg (v :: ·) seq,h,out,?_,?_⟩
    · intro w hw
      by_cases mem : w ∈ vs
      · exact got w mem
      · have e : w = v := (List.mem_cons.mp hw).resolve_right mem
        rw [left w mem, e]
        simp
    · intro w hw
      simp only [List.mem_cons, not_or] at hw
      exact (left w hw.2).trans (ite_eq_right hw.1)

end Strategy

namespace Study

variable (s : Study D I) (S : Mask D → Prop) (f : Mask D → Y)

/-- A positive verdict includes both measured answers and a single
    affordable intervention shared by the two starts. -/
def Observed (B : Nat) : Verdict D I Y → Prop
  | none => True
  | some w =>
    let x := join (s.start w.left) w.loss
    let y := join (s.start w.right) w.loss
    s.cost w.loss ≤ B ∧ S x ∧ S y ∧ f x = w.first ∧ f y = w.second ∧ w.first ≠ w.second

def ByPrice (t : Nat) (out : Verdict D I Y) : Prop :=
  ∃ w, out = some w ∧ s.cost w.loss ≤ t

/-- Matching the threshold predicate at every affordable price forces
    the verdict to be cheapest, or empty when there is no disagreement. -/
def Correct (B : Nat) (out : Verdict D I Y) : Prop :=
  s.Observed S f B out ∧ ∀ t, t ≤ B →
    (s.Witness (fun _ => True) f t ↔ s.ByPrice t out)

def Exact (B : Nat) (a : Strategy D I Y) : Prop :=
  ∀ g, Agrees S f g → s.Correct (fun v => S v ∨ v ∈ a.calls g) g B (a.answer g)

variable {s S f} {B H : Nat}

theorem adaptive_lower (diff : ∃ i j, s.start i ≠ s.start j)
    (labels : ∃ a b : Y, a ≠ b) (cut : s.Cutoff S f B H) :
    ∃ g, Agrees S f g ∧ ∀ a : Strategy D I Y, s.Exact S f B a →
      ∀ v, s.Need S H v → v ∈ a.calls g := by
  obtain ⟨g,ext,force⟩ := lower_bound diff labels cut
  refine ⟨g,ext,fun a ok => force (fun v => v ∈ a.calls g) ?_⟩
  intro h same t aff
  have eh : Agrees S f h := fun v sv => (ext v sv).trans (same v (Or.inl sv))
  have eq := (a.unchanged (g := g) (h := h) (fun v hv => same v (Or.inr hv))).2
  rw [(ok g ext).2 t aff, (ok h eh).2 t aff, eq]


/-- After measuring all needed masks a correct verdict exists. -/
private theorem measured (cut : s.Cutoff S f B H) {g : Mask D → Y} (ext : Agrees S f g) :
    ∃ out, s.Correct (fun v => S v ∨ s.Need S H v) g B out := by
  classical
  by_cases hit : ∃ r, r ≤ B ∧ s.Witness (fun _ => True) g r
  · obtain ⟨aff,w⟩ := Nat.find_spec hit
    obtain ⟨x,y,⟨i,j,z,hz,hx,hy⟩,knownx,knowny,ne⟩ := upper_bound cut ext aff w
    let report : Finding D I Y := ⟨i,j,z,g x,g y⟩
    refine ⟨some report,?_,?_⟩
    · show s.Observed _ _ _ (some report)
      simp only [Observed, report, ← hx, ← hy]
      exact ⟨hz.trans aff,knownx,knowny,trivial,trivial,ne⟩
    · intro r hr
      constructor
      · exact fun earlier => ⟨report,rfl,hz.trans (Nat.find_min' hit ⟨hr,earlier⟩)⟩
      · rintro ⟨d,eq,hd⟩
        cases Option.some.inj eq
        exact ⟨x,y,⟨i,j,z,hd,hx,hy⟩,trivial,trivial,ne⟩
  · refine ⟨none,trivial,fun t aff => ⟨fun e => (hit ⟨t,aff,e⟩).elim,?_⟩⟩
    rintro ⟨_,eq,_⟩
    contradiction

private theorem reuse {g h : Mask D → Y} {out : Verdict D I Y} (cut : s.Cutoff S f B H)
    (eg : Agrees S f g) (eh : Agrees S f h)
    (same : Agrees (fun v => S v ∨ s.Need S H v) h g)
    (ok : s.Correct (fun v => S v ∨ s.Need S H v) h B out) :
    s.Correct (fun v => S v ∨ s.Need S H v) g B out := by
  constructor
  · have obs := ok.1
    cases out with
    | none => trivial
    | some d =>
      obtain ⟨aff,x,y,i,j,ne⟩ := obs
      exact ⟨aff,x,y,(same _ x).symm.trans i,(same _ y).symm.trans j,ne⟩
  · intro t aff
    rw [← ok.2 t aff]
    constructor
    · intro w
      obtain ⟨x,y,e,kx,ky,ne⟩ := upper_bound cut eg aff w
      exact ⟨x,y,e,trivial,trivial,by rw [same x kx,same y ky]; exact ne⟩
    · intro w
      obtain ⟨x,y,e,kx,ky,ne⟩ := upper_bound cut eh aff w
      exact ⟨x,y,e,trivial,trivial,by rw [← same x kx,← same y ky]; exact ne⟩

/-- A nonadaptive strategy works in any fixed order of the needed masks.
    Constructing its leaves uses classical choice. -/
theorem adaptive_upper (cut : s.Cutoff S f B H) (vs : List (Mask D))
    (mem : ∀ v, v ∈ vs ↔ s.Need S H v) :
    ∃ a : Strategy D I Y, s.Exact S f B a ∧ ∀ g, a.calls g = vs := by
  classical
  let decode := fun h => if ext : Agrees S f h then (measured cut ext).choose else none
  refine ⟨Strategy.survey decode vs f,?_,fun g => (Strategy.survey_spec decode vs f g).1⟩
  intro g eg
  obtain ⟨seq,h,ans,got,left⟩ := Strategy.survey_spec decode vs f g
  have eh : Agrees S f h := fun v sv =>
    (left v (fun hv => ((mem v).mp hv).1 sv)).symm
  have same : Agrees (fun v => S v ∨ s.Need S H v) h g := by
    rintro v (sv|need)
    · exact (eh v sv).symm.trans (eg v sv)
    · exact got v ((mem v).mpr need)
  simp only [seq,mem,ans,decode,dite_eq_left eh]
  exact reuse cut eg eh same (measured cut eh).choose_spec

variable [Fintype D]

/-- The finite set of new, reachable masks strictly below the cutoff. -/
noncomputable def required (s : Study D I) (S : Mask D → Prop) (H : Nat) :
    Finset (Mask D) := by
  classical
  exact Finset.univ.filter (s.Need S H)

theorem mem_required (v : Mask D) : v ∈ s.required S H ↔ s.Need S H v := by
  classical
  simp [required]

/-- Exact worst-case number of additional calls. One strategy attains
    the bound on every completion. A single completion forces at least
    that many calls from every correct deterministic strategy. -/
theorem minimax (diff : ∃ i j, s.start i ≠ s.start j)
    (labels : ∃ a b : Y, a ≠ b) (cut : s.Cutoff S f B H) :
    (∃ a : Strategy D I Y, s.Exact S f B a ∧
      ∀ g, (a.calls g).length = (s.required S H).card) ∧
    (∃ g, Agrees S f g ∧ ∀ a : Strategy D I Y, s.Exact S f B a →
      (s.required S H).card ≤ (a.calls g).length) := by
  let vs := (s.required S H).toList
  have mem : ∀ v, v ∈ vs ↔ s.Need S H v := fun v => Finset.mem_toList.trans (mem_required v)
  have len : vs.length = (s.required S H).card := Finset.length_toList _
  obtain ⟨a,exactA,seq⟩ := adaptive_upper cut vs mem
  obtain ⟨g,ext,forced⟩ := adaptive_lower diff labels cut
  refine ⟨⟨a,exactA,fun h => by rw [seq h,len]⟩,g,ext,?_⟩
  intro b exactB
  rw [← len]
  have nd : vs.Nodup := Finset.nodup_toList _
  exact nd.length_le_of_subset fun v hv => forced b exactB v ((mem v).mp hv)


/-- Repeated calls and previously known masks can even be free. -/
noncomputable def fresh (S : Mask D → Prop) (a : Strategy D I Y) (g : Mask D → Y) :
    Finset (Mask D) := by
  classical
  exact (a.calls g).toFinset.filter (fun v => ¬ S v)

/-- A worst-case allowance for distinct new calls suffices exactly when
    it covers the cardinality of the strict-cutoff set. -/
theorem minimax_iff (diff : ∃ i j, s.start i ≠ s.start j)
    (labels : ∃ a b : Y, a ≠ b) (cut : s.Cutoff S f B H) (n : Nat) :
    (∃ a : Strategy D I Y, s.Exact S f B a ∧
      ∀ g, Agrees S f g → (fresh S a g).card ≤ n) ↔
      (s.required S H).card ≤ n := by
  classical
  constructor
  · rintro ⟨a,ha,limit⟩
    obtain ⟨g,ext,forced⟩ := adaptive_lower diff labels cut
    apply Nat.le_trans _ (limit g ext)
    apply Finset.card_le_card
    intro v hv
    have need := (mem_required v).mp hv
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (forced a ha v need), need.1⟩
  · intro enough
    obtain ⟨a,ha,num⟩ := (minimax diff labels cut).1
    refine ⟨a,ha,fun g _ => ?_⟩
    have size : (fresh S a g).card ≤ (a.calls g).length :=
      (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)
    exact size.trans ((num g).le.trans enough)

omit [Fintype D] in
theorem identical_exact (S : Mask D → Prop) (f : Mask D → Y) (B : Nat)
    (eq : ∀ i j, s.start i = s.start j) :
    s.Exact S f B (.stop none) := by
  intro g _
  refine ⟨trivial,fun t _ => ⟨fun w => (identical eq w).elim,?_⟩⟩
  rintro ⟨_,e,_⟩
  contradiction

/-- A shared loss is priced once, even when several starts contain it. -/
noncomputable def additive (starts : I → Mask D) (price : D → Nat)
    (pos : ∀ d, 0 < price d) : Study D I := by
  classical
  refine ⟨starts,fun z => ∑ d, if z d then price d else 0,?_⟩
  rintro a b sub ⟨d,hb,ha⟩
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : a i
    · simp [hi, sub i hi]
    · simp [hi]
  · exact ⟨d,Finset.mem_univ _,by simp [hb,ha,pos d]⟩

/-- The paper's positive additive model. The cutoff always exists.
    The initial transcript is the restriction of f to S. -/
theorem additive_minimax (starts : I → Mask D) (price : D → Nat)
    (pos : ∀ d, 0 < price d) (diff : ∃ i j, starts i ≠ starts j)
    (labels : ∃ a b : Y, a ≠ b) (S : Mask D → Prop) (f : Mask D → Y) (B : Nat) :
    let study := additive starts price pos
    ∃ H, study.Cutoff S f B H ∧ ∀ n : Nat,
      (∃ a : Strategy D I Y, study.Exact S f B a ∧
        ∀ g, Agrees S f g → (fresh S a g).card ≤ n) ↔
        (study.required S H).card ≤ n := by
  obtain ⟨H,cut⟩ := cutoff_exists (additive starts price pos) S f B
  exact ⟨H,cut,fun n => minimax_iff diff labels cut n⟩

end Study
end Replay

#print axioms Replay.Study.minimax
#print axioms Replay.Study.additive_minimax
