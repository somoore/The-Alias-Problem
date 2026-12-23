import Std

/- The Alias Problem. Reusable observations of deterministic investigations.
   Use predicates for sets. A threshold is inclusive and B + 1 denotes infinity.
   The result concerns exactly which calls are needed in the worst case. -/
namespace Replay
variable {D I Y : Type}

abbrev Mask (D : Type) := D → Prop

def join (x z : Mask D) : Mask D := fun d => x d ∨ z d

/-- Positive additive prices on finite sets satisfy this weaker hypothesis. -/
structure Study (D I : Type) where
  start : I → Mask D
  cost : Mask D → Nat
  strict : ∀ a b, (∀ d, a d → b d) → (∃ d, b d ∧ ¬ a d) → cost a < cost b

namespace Study
variable (s : Study D I)

def context (x : Mask D) : Mask D := fun d => x d ∧ ¬ ∃ i, s.start i d

/-- Equivalent to the access price being at most t. -/
def Reach (t : Nat) (x : Mask D) : Prop :=
  ∃ i z, s.cost z ≤ t ∧ x = join (s.start i) z

/-- Loops are harmless. An edge with distinct endpoints uses different starts. -/
def Edge (t : Nat) (x y : Mask D) : Prop :=
  ∃ i j z, s.cost z ≤ t ∧ x = join (s.start i) z ∧ y = join (s.start j) z

variable {s} {t u : Nat} {x y : Mask D}

theorem Reach.mono (h : s.Reach t x) (le : t ≤ u) : s.Reach u x := by
  obtain ⟨i,z,hz,e⟩ := h
  exact ⟨i,z,Nat.le_trans hz le,e⟩

theorem Edge.mono (h : s.Edge t x y) (le : t ≤ u) : s.Edge u x y := by
  obtain ⟨i,j,z,hz,e,f⟩ := h
  exact ⟨i,j,z,Nat.le_trans hz le,e,f⟩

theorem Edge.ends (h : s.Edge t x y) : s.Reach t x ∧ s.Reach t y := by
  obtain ⟨i,j,z,hz,e,f⟩ := h
  exact ⟨⟨i,z,hz,e⟩,⟨j,z,hz,f⟩⟩

theorem Edge.symm (h : s.Edge t x y) : s.Edge t y x := by
  obtain ⟨i,j,z,hz,e,f⟩ := h
  exact ⟨j,i,z,hz,f,e⟩

theorem Edge.same (h : s.Edge t x y) : s.context x = s.context y := by
  obtain ⟨i,j,z,_,rfl,rfl⟩ := h
  funext d
  apply propext
  constructor
  · rintro ⟨hi|hz,hn⟩
    · exact (hn ⟨i,hi⟩).elim
    · exact ⟨Or.inr hz,hn⟩
  · rintro ⟨hj|hz,hn⟩
    · exact (hn ⟨j,hj⟩).elim
    · exact ⟨Or.inr hz,hn⟩

/-- A non-root can take a single edge to a strictly cheaper representation.
    If the representation was redundant, this step can be a loop. -/
private theorem descend (h : s.Reach t x) :
    (∃ i, s.cost (s.context x) ≤ t ∧ x = join (s.start i) (s.context x)) ∨
    (∃ y r, r < t ∧ s.Edge t x y ∧ s.Reach r y) := by
  obtain ⟨i,z,hz,rfl⟩ := h
  by_cases shared : ∃ d j, z d ∧ s.start j d
  · obtain ⟨d,j,hd,hj⟩ := shared
    let v : Mask D := fun a => z a ∧ a ≠ d
    have cheap := s.strict v z (fun _ ha => ha.1) ⟨d,hd,fun ha => ha.2 rfl⟩
    refine Or.inr ⟨join (s.start j) z, s.cost v, Nat.lt_of_lt_of_le cheap hz,
      ⟨i,j,z,hz,rfl,rfl⟩, j,v,Nat.le_refl _,?_⟩
    funext a
    apply propext
    constructor
    · rintro (ha|ha)
      · exact Or.inl ha
      · by_cases ad : a = d
        · exact Or.inl (ad.symm ▸ hj)
        · exact Or.inr ⟨ha,ad⟩
    · rintro (ha|ha)
      · exact Or.inl ha
      · exact Or.inr ha.1
  · have e : s.context (join (s.start i) z) = z := by
      funext d
      apply propext
      constructor
      · rintro ⟨hi|hd,hn⟩
        · exact (hn ⟨i,hi⟩).elim
        · exact hd
      · intro hd
        refine ⟨Or.inr hd,?_⟩
        rintro ⟨j,hj⟩
        exact shared ⟨d,j,hd,hj⟩
    exact Or.inl ⟨i,by rw [e]; exact hz,by rw [e]⟩

/-- Any reached input has a different neighbor at the same threshold,
    provided at least two starts differ. -/
theorem neighbor (diff : ∃ i j, s.start i ≠ s.start j) (h : s.Reach t x) :
    ∃ y, x ≠ y ∧ s.Edge t x y := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases descend h with ⟨i,hc,hx⟩ | ⟨y,r,lt,e,hr⟩
    · obtain ⟨j,k,hjk⟩ := diff
      have inj : ∀ a b, join (s.start a) (s.context x) =
          join (s.start b) (s.context x) → s.start a = s.start b := by
        intro a b eq
        funext d
        apply propext
        constructor
        · intro ha
          have v : join (s.start b) (s.context x) d := eq ▸ Or.inl ha
          exact v.elim id fun w => (w.2 ⟨a,ha⟩).elim
        · intro hb
          have v : join (s.start a) (s.context x) d := eq.symm ▸ Or.inl hb
          exact v.elim id fun w => (w.2 ⟨b,hb⟩).elim
      by_cases hj : x = join (s.start j) (s.context x)
      · exact ⟨_,fun hk => hjk (inj _ _ (hj.symm.trans hk)),i,k,_,hc,hx,rfl⟩
      · exact ⟨_,hj,i,j,_,hc,hx,rfl⟩
    · by_cases eq : x = y
      · subst y
        obtain ⟨w,ne,ed⟩ := ih r lt hr
        exact ⟨w,ne,ed.mono (Nat.le_of_lt lt)⟩
      · exact ⟨y,eq,e⟩

/-- A path whose endpoints and intermediate vertices have been observed. -/
inductive Path (s : Study D I) (S : Mask D → Prop) (t : Nat) : Mask D → Mask D → Prop
  | edge {x y : Mask D} : S x → S y → s.Edge t x y → Path s S t x y
  | trans {a b c} : Path s S t a b → Path s S t b c → Path s S t a c

variable {S : Mask D → Prop}

theorem Path.same (h : s.Path S t x y) : s.context x = s.context y := by
  induction h with
  | edge _ _ e => exact e.same
  | trans _ _ ab bc => exact ab.trans bc

/-- Connectivity persists even if all unobserved vertices at exactly t
    are dropped. This is the key to avoiding queries at the cutoff. -/
theorem connected (known : ∀ v r, r < t → s.Reach r v → S v)
    (hx : s.Reach t x) (hy : s.Reach t y) (sx : S x) (sy : S y)
    (same : s.context x = s.context y) : s.Path S t x y := by
  suffices aux : ∀ (n p q : Nat) (a b : Mask D), p + q = n → p ≤ t → q ≤ t →
      s.Reach p a → s.Reach q b → S a → S b → s.context a = s.context b →
      s.Path S t a b from aux _ t t x y rfl (by omega) (by omega) hx hy sx sy same
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p q a b sum hp hq ha hb sa sb eq
    rcases descend ha with ⟨i,hi,ai⟩ | ⟨v,r,lt,e,hr⟩
    · rcases descend hb with ⟨j,_,bj⟩ | ⟨v,r,lt,e,hr⟩
      · rw [← eq] at bj
        exact .edge sa sb ⟨i,j,_,Nat.le_trans hi hp,ai,bj⟩
      · have sv := known v r (by omega) hr
        exact .trans (ih (p+r) (by omega) p r a v rfl hp (by omega) ha hr sa sv
                       (eq.trans e.same)) (.edge sv sb (e.symm.mono hq))
    · have sv := known v r (by omega) hr
      exact .trans (.edge sa sv (e.mono hp))
        (ih (r+q) (by omega) r q v b rfl (by omega) hq hr hb sv sb (e.same.symm.trans eq))

variable (s) (S) (f : Mask D → Y)

/-- S restricts which entries of f are known. Values elsewhere are irrelevant. -/
def Conflict (t : Nat) : Prop :=
  ∃ a b, s.Reach t a ∧ s.Reach t b ∧ S a ∧ S b ∧ s.context a = s.context b ∧ f a ≠ f b

def Witness (t : Nat) : Prop :=
  ∃ a b, s.Edge t a b ∧ S a ∧ S b ∧ f a ≠ f b

def Cutoff (B H : Nat) : Prop :=
  H ≤ B + 1 ∧ (∀ r, r < H → ¬s.Conflict S f r) ∧ (H ≤ B → s.Conflict S f H)

def Need (H : Nat) (v : Mask D) : Prop := ¬ S v ∧ ∃ r, r < H ∧ s.Reach r v

def Agrees (g : Mask D → Y) : Prop := ∀ v, S v → f v = g v

variable {s S f} {g : Mask D → Y} {B H : Nat}

theorem cutoff_exists (s : Study D I) (S : Mask D → Prop) (f : Mask D → Y) (B : Nat) :
    ∃ H, s.Cutoff S f B H := by
  suffices aux : ∀ n, (s.Conflict S f n ∨ n = B+1) → n ≤ B+1 →
      ∃ H, s.Cutoff S f B H from aux (B+1) (Or.inr rfl) (by omega)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h le
    by_cases earlier : ∃ r, r < n ∧ s.Conflict S f r
    · obtain ⟨r,lt,hr⟩ := earlier
      exact ih r lt (Or.inl hr) (by omega)
    · exact ⟨n,le,fun r lt conf => earlier ⟨r,lt,conf⟩,
        fun hn => h.resolve_right (by omega)⟩

theorem Path.witness (path : s.Path S t x y) (ne : f x ≠ f y) : s.Witness S f t := by
  induction path with
  | edge sa sb e => exact ⟨_,_,e,sa,sb,ne⟩
  | @trans a b c _ _ ab bc =>
    by_cases eq : f a = f b
    · exact bc (fun h => ne (eq.trans h))
    · exact ab eq

/-- At every affordable threshold, any disagreement has a direct witness
    with both endpoints measured after purchasing Need. In particular this
    applies at the first disagreement threshold, including H itself. -/
theorem upper_bound (cut : s.Cutoff S f B H) (ext : Agrees S f g) (aff : t ≤ B)
    (existsDiff : s.Witness (fun _ => True) g t) :
    s.Witness (fun v => S v ∨ s.Need S H v) g t := by
  let seen := fun v => S v ∨ s.Need S H v
  have known : ∀ v r, r < H → s.Reach r v → seen v := by
    intro v r lt hv
    by_cases sv : S v
    · exact Or.inl sv
    · exact Or.inr ⟨sv,r,lt,hv⟩
  by_cases lt : t < H
  · obtain ⟨a,b,e,_,_,ne⟩ := existsDiff
    exact ⟨a,b,e,known _ _ lt e.ends.1,known _ _ lt e.ends.2,ne⟩
  · obtain ⟨a,b,ha,hb,sa,sb,eq,ne⟩ := cut.2.2 (by omega)
    have p := connected known ha hb (Or.inl sa) (Or.inl sb) eq
    have neq : g a ≠ g b := by rw [← ext _ sa, ← ext _ sb]; exact ne
    obtain ⟨u,v,e,su,sv,n⟩ := p.witness neq
    exact ⟨u,v,e.mono (by omega),su,sv,n⟩

/-- Extend the transcript consistently by making all vertices reached
    strictly below H constant within each context. -/
theorem high_completion (cut : s.Cutoff S f B H) :
    ∃ g, Agrees S f g ∧ ∀ r, r < H → ¬s.Witness (fun _ => True) g r := by
  classical
  let mem := fun (w v : Mask D) =>
    S v ∧ s.context v = w ∧ ∃ r, r < H ∧ s.Reach r v
  let label := fun w => if h : ∃ v, mem w v then f (Classical.choose h) else f w
  have localEq : ∀ v r, S v → r < H → s.Reach r v → f v = label (s.context v) := by
    intro v r sv lt hv
    have ex : ∃ u, mem (s.context v) u := ⟨v,sv,rfl,r,lt,hv⟩
    dsimp only [label]
    rw [dite_eq_left ex]
    obtain ⟨su,eq,a,al,ha⟩ := Classical.choose_spec ex
    exact Classical.byContradiction fun ne =>
      cut.2.1 (max r a) (by omega) ⟨_,_,hv.mono (by omega),ha.mono (by omega),sv,su,eq.symm,ne⟩
  let g := fun v => if S v then f v else label (s.context v)
  have early : ∀ v r, r < H → s.Reach r v → g v = label (s.context v) := by
    intro v r lt hv
    dsimp only [g]
    split
    · exact localEq _ _ (by assumption) lt hv
    · rfl
  refine ⟨g,fun v sv => by simp [g,sv],?_⟩
  rintro r lt ⟨a,b,e,_,_,ne⟩
  exact ne (by rw [early _ _ lt e.ends.1, early _ _ lt e.ends.2, e.same])

/-- One hard completion works simultaneously for every prospective set Q of
    additional queries. Any set that determines whether there is disagreement
    at each affordable threshold must contain every member of Need. -/
theorem lower_bound (diff : ∃ i j, s.start i ≠ s.start j)
    (labels : ∃ a b : Y, a ≠ b) (cut : s.Cutoff S f B H) :
    ∃ g, Agrees S f g ∧ ∀ Q : Mask D → Prop,
      (∀ h, Agrees (fun v => S v ∨ Q v) g h → ∀ r, r ≤ B →
        (s.Witness (fun _ => True) g r ↔ s.Witness (fun _ => True) h r)) →
      ∀ v, s.Need S H v → Q v := by
  classical
  obtain ⟨g,ext,high⟩ := high_completion cut
  refine ⟨g,ext,?_⟩
  rintro Q exactPrice v ⟨missing,r,lt,hv⟩
  apply Classical.byContradiction
  intro unread
  obtain ⟨w,ne,e⟩ := neighbor diff hv
  obtain ⟨a,b,ab⟩ := labels
  have other : ∃ y, y ≠ g w := by
    by_cases eq : a = g w
    · exact ⟨b,fun eb => ab (eq.trans eb.symm)⟩
    · exact ⟨a,eq⟩
  obtain ⟨y,ny⟩ := other
  let h := fun u => if u = v then y else g u
  have agree : Agrees (fun u => S u ∨ Q u) g h := by
    intro u hu
    have uv : u ≠ v := fun eq => (eq ▸ hu : S v ∨ Q v).elim missing unread
    simp [h,uv]
  have changed : h v ≠ h w := by simpa [h,Ne.symm ne] using ny
  have bound := cut.1
  exact high r lt ((exactPrice h agree r (by omega)).mpr ⟨v,w,e,trivial,trivial,changed⟩)

/-- Once the endpoints are read, the disagreement can be checked for
    every table agreeing on them. -/
private theorem transfer {P : Mask D → Prop} (w : s.Witness P f t)
    (ext : Agrees P f g) : s.Witness (fun _ => True) g t := by
  obtain ⟨a,b,e,pa,pb,ne⟩ := w
  exact ⟨a,b,e,trivial,trivial,by rw [← ext _ pa, ← ext _ pb]; exact ne⟩

/-- On the hard completion, the sets of extra inputs determining the first
    disagreement price are exactly the supersets of Need. -/
theorem exact_certificate (diff : ∃ i j, s.start i ≠ s.start j)
    (labels : ∃ a b : Y, a ≠ b) (cut : s.Cutoff S f B H) :
    ∃ g, Agrees S f g ∧ ∀ Q : Mask D → Prop,
      (∀ h, Agrees (fun v => S v ∨ Q v) g h → ∀ r, r ≤ B →
        (s.Witness (fun _ => True) g r ↔ s.Witness (fun _ => True) h r)) ↔
      ∀ v, s.Need S H v → Q v := by
  obtain ⟨g,ext,low⟩ := lower_bound diff labels cut
  refine ⟨g,ext,fun Q => ⟨low Q,?_⟩⟩
  intro cover h same r aff
  have ag : Agrees (fun v => S v ∨ s.Need S H v) g h :=
    fun v p => same v (p.imp_right (cover v))
  have eh : Agrees S f h := fun v sv => (ext v sv).trans (same v (Or.inl sv))
  exact ⟨fun w => transfer (upper_bound cut ext aff w) ag,
    fun w => transfer (upper_bound cut eh aff w) (fun v p => (ag v p).symm)⟩

/-- If all starts agree, no calls are needed regardless of the answers. -/
theorem identical (eq : ∀ i j, s.start i = s.start j) : ¬ s.Witness S f t := by
  rintro ⟨a,b,⟨i,j,z,_,rfl,rfl⟩,_,_,ne⟩
  exact ne (by rw [eq i j])

/-- Reach is precisely the test obtained by pricing only the extra losses
    beyond a contained start. -/
theorem access_iff : s.Reach t x ↔
    ∃ i, (∀ d, s.start i d → x d) ∧ s.cost (fun d => x d ∧ ¬s.start i d) ≤ t := by
  constructor
  · rintro ⟨i,z,le,rfl⟩
    refine ⟨i,fun _ h => Or.inl h,?_⟩
    let v : Mask D := fun d => join (s.start i) z d ∧ ¬ s.start i d
    have sub : ∀ d, v d → z d := fun _ h => h.1.resolve_left h.2
    by_cases proper : ∃ d, z d ∧ ¬ v d
    · exact Nat.le_trans (Nat.le_of_lt (s.strict v z sub proper)) le
    · have eq : v = z := by
        funext d
        exact propext ⟨sub d,fun h => Classical.byContradiction fun hn => proper ⟨d,h,hn⟩⟩
      change s.cost v ≤ t
      rw [eq]
      exact le
  · rintro ⟨i,sub,le⟩
    refine ⟨i,_,le,?_⟩
    funext d
    apply propext
    constructor
    · intro h
      by_cases hd : s.start i d
      · exact Or.inl hd
      · exact Or.inr ⟨h,hd⟩
    · exact fun h => h.elim (sub d) And.left

end Study
end Replay
