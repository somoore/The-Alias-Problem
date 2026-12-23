import Std

/- The Alias Problem. Lean 4.37.1, standard library only.
   The receipt encoder sees the broker's input, never the selected failure pattern. -/
namespace Alias

section Kernel
variable {H A Z X C : Type}

/-- The recipient sees both a feasible report and the trusted receipt symbol. -/
def Identifies (actor : H → A) (possible : H → Z → Prop) (send : H → C) : Prop :=
  ∀ h k z, possible h z → possible k z → send h = send k → actor h = actor k

/-- Vertices are inputs the issuer can distinguish. An edge can be a loop. -/
def Edge (actor : H → A) (possible : H → Z → Prop) (input : H → X) (x y : X) : Prop :=
  ∃ h k z, input h = x ∧ input k = y ∧ possible h z ∧ possible k z ∧ actor h ≠ actor k

theorem coloring (actor : H → A) (possible : H → Z → Prop) (input : H → X) (code : X → C) :
    Identifies actor possible (code ∘ input) ↔
    ∀ x y, Edge actor possible input x y → code x ≠ code y := by
  constructor
  · rintro ok _ _ ⟨h,k,z,rfl,rfl,ph,pk,ne⟩ eq
    exact ne (ok h k z ph pk eq)
  · intro sep h k z ph pk eq
    exact Classical.byContradiction fun ne =>
      sep (input h) (input k) ⟨h,k,z,rfl,rfl,ph,pk,ne⟩ eq

/-- Each local two-agent roster has a report compatible with either slot.
    A one-bit receipt must be a slot with one fixed flip per roster. -/
theorem orientations (actor : X × Bool → A) (possible : X × Bool → Z → Prop)
    (localPair : ∀ x, ∃ z, possible (x,false) z ∧ possible (x,true) z ∧
                        actor (x,false) ≠ actor (x,true)) :
    (∃ code : X × Bool → Bool, Identifies actor possible code) ↔
    ∃ flip : X → Bool, ∀ h k, Edge actor possible id h k →
      (h.2 ^^ flip h.1) ≠ (k.2 ^^ flip k.1) := by
  constructor
  · rintro ⟨code, ok⟩
    have sep := (coloring actor possible id code).mp ok
    have normal : ∀ h : X × Bool, (h.2 ^^ code (h.1,false)) = code h := by
      rintro ⟨x, b⟩
      obtain ⟨z,p,q,ne⟩ := localPair x
      have diff := sep (x,true) (x,false) ⟨_,_,z,rfl,rfl,q,p,Ne.symm ne⟩
      cases b <;> simp [Bool.eq_not_of_ne diff]
    exact ⟨fun x => code (x,false), fun h k e => by dsimp only; rw [normal, normal]; exact sep h k e⟩
  · rintro ⟨flip,sep⟩
    let code := fun h : X × Bool => h.2 ^^ flip h.1
    exact ⟨code, (coloring actor possible id code).mpr sep⟩

/-- An ordered pair is the already shared roster. The slot is the extra bit. -/
def caller (h : (A × A) × Bool) : A := if h.2 then h.1.2 else h.1.1

def roster (h : (A × A) × Bool) (z : A × A) : Prop := h.1 = z ∧ z.1 ≠ z.2

theorem slot_works : Identifies (@caller A) roster Prod.snd := by
  rintro ⟨p,b⟩ ⟨q,c⟩ z ⟨hp,_⟩ ⟨hq,_⟩ e
  change p = z at hp
  change q = z at hq
  change b = c at e
  subst p q b
  rfl

theorem stable_iff (badge : A → C) :
    Identifies caller roster (badge ∘ caller) ↔ ∀ a b, badge a = badge b → a = b := by
  constructor
  · intro ok a b eq
    exact Classical.byContradiction fun ne => ne
      (ok ((a,b),false) ((a,b),true) (a,b) ⟨rfl,ne⟩ ⟨rfl,ne⟩ eq)
  · exact fun injective h k _ _ _ eq => injective (caller h) (caller k) eq

/-- The retained pair may drift, but it must still contain the actual caller. -/
def drift (h : (A × A) × Bool) (z : A × A) : Prop :=
  h.1.1 ≠ h.1.2 ∧ z.1 ≠ z.2 ∧ (caller h = z.1 ∨ caller h = z.2)

def Candidate (p : (A × A) × Bool → A × A → Prop) (z : A × A) (a : A) :=
  ∃ h, p h z ∧ caller h = a

theorem roster_candidates (z : A × A) (a : A) :
    Candidate roster z a ↔ z.1 ≠ z.2 ∧ (a = z.1 ∨ a = z.2) := by
  constructor
  · rintro ⟨⟨p,b⟩,⟨hp,ne⟩,rfl⟩
    change p = z at hp
    subst p
    exact ⟨ne, by cases b <;> simp [caller]⟩
  · rintro ⟨ne, e|e⟩
    · exact ⟨(z,false),⟨rfl,ne⟩,e.symm⟩
    · exact ⟨(z,true),⟨rfl,ne⟩,e.symm⟩

/-- Even the *names* at every report agree in the two models. -/
theorem same_candidates (z : A × A) (a : A) :
    Candidate roster z a ↔ Candidate drift z a := by
  constructor
  · rintro ⟨⟨p,b⟩,⟨hp,ne⟩,rfl⟩
    change p = z at hp
    subst p
    exact ⟨(z,b),⟨ne,ne,by cases b <;> simp [caller]⟩,rfl⟩
  · rintro ⟨h,⟨_,ne,hz⟩,rfl⟩
    cases hz with
    | inl eq => exact ⟨(z,false),⟨rfl,ne⟩,eq.symm⟩
    | inr eq => exact ⟨(z,true),⟨rfl,ne⟩,eq.symm⟩

/-- The broker can use its whole local pair and slot in BOTH models.
    In the drift model, even contextual codes require an injective alphabet. -/
theorem alias_gap (x y : A) (xy : x ≠ y) :
    (∃ f : (A × A) × Bool → C, Identifies caller drift f) ↔
    ∃ badge : A → C, ∀ a b, badge a = badge b → a = b := by
  classical
  constructor
  · rintro ⟨f,ok⟩
    let other := fun a => if a = x then y else x
    have dif (a : A) : a ≠ other a := by
      unfold other
      split <;> simp_all
    refine ⟨fun a => f ((a,other a),false),?_⟩
    intro a b eq
    by_cases ab : a = b
    · exact ab
    · exact ok ((a,other a),false) ((b,other b),false) (a,b)
        ⟨dif a,ab,Or.inl rfl⟩ ⟨dif b,ab,Or.inr rfl⟩ eq
  · rintro ⟨badge,inj⟩
    exact ⟨badge ∘ caller, fun h k _ _ _ eq => inj (caller h) (caller k) eq⟩

theorem no_constant (x y : A) (xy : x ≠ y) (c : C) :
    ¬ Identifies (@caller A) roster (fun _ => c) :=
  fun ok => xy (ok ((x,y),false) ((x,y),true) (x,y) ⟨rfl,xy⟩ ⟨rfl,xy⟩ rfl)

/-- Three pairwise overlaps obstruct every one-bit encoder, even when each
    individual report permits at most two agents. -/
theorem triangle (actor : H → A) (possible : H → Z → Prop) (a b c : H)
    (ab : Edge actor possible id a b) (bc : Edge actor possible id b c)
    (ca : Edge actor possible id c a) :
    ¬ ∃ code : H → Bool, Identifies actor possible code := by
  rintro ⟨code, ok⟩
  have e := (coloring actor possible id code).mp ok
  have u := Bool.eq_not_of_ne (e a b ab)
  have v := Bool.eq_not_of_ne (e b c bc)
  exact e c a ca (by rw [u, v]; simp)

end Kernel

/- A finite custody model. Each row is one possible execution and one
   allowed failure pattern. none permits any value on this channel.
   Multiple rows can describe the same execution. -/
structure Row where
  pair : Nat × Nat
  slot : Bool
  readout : Nat → Option Nat

abbrev Report := Nat → Nat
abbrev Encoder := (Nat × Nat) × Bool → Nat

def Row.input (r : Row) := (r.pair, r.slot)
def Row.agent (r : Row) := caller r.input

def Fits (channels : List Nat) (r : Row) (z : Report) : Prop :=
  ∀ i ∈ channels, ∀ n, r.readout i = some n → z i = n

def merge (r s : Row) : Report := fun i => (r.readout i).getD ((s.readout i).getD 0)

def overlap (channels : List Nat) (r s : Row) : Bool :=
  channels.all fun i => match r.readout i, s.readout i with
    | some a, some b => a == b
    | _, _ => true

theorem merge_correct (cs : List Nat) (r s : Row) :
    overlap cs r s = true ↔ Fits cs r (merge r s) ∧ Fits cs s (merge r s) := by
  unfold overlap
  rw [List.all_eq_true]
  constructor
  · intro agree
    constructor
    · intro i _ n e
      simp [merge,e]
    · intro i hi n e
      specialize agree i hi
      cases h : r.readout i <;> simp_all [merge]
  · rintro ⟨p,q⟩ i hi
    cases a : r.readout i <;> cases b : s.readout i <;> try rfl
    exact beq_iff_eq.mpr ((p i hi _ a).symm.trans (q i hi _ b))

theorem overlap_iff (cs : List Nat) (r s : Row) :
    overlap cs r s = true ↔ ∃ z, Fits cs r z ∧ Fits cs s z := by
  constructor
  · exact fun e => ⟨merge r s, (merge_correct cs r s).mp e⟩
  · rintro ⟨z,p,q⟩
    unfold overlap
    rw [List.all_eq_true]
    intro i hi
    cases a : r.readout i <;> cases b : s.readout i <;> try rfl
    exact beq_iff_eq.mpr ((p i hi _ a).symm.trans (q i hi _ b))

def collision (cs : List Nat) (send : Encoder) (r s : Row) : Bool :=
  r.agent != s.agent && send r.input == send s.input && overlap cs r s

/-- A finite check against the full report semantics. -/
def check (rows : List Row) (cs : List Nat) (send : Encoder) : Option (Row × Row) :=
  rows.findSome? fun r => ((fun s => (r,s)) <$> rows.find? (collision cs send r))

def admitted (rows : List Row) (cs : List Nat) (r : Row) (z : Report) : Prop :=
  r ∈ rows ∧ Fits cs r z

theorem check_correct (rows : List Row) (cs : List Nat) (send : Encoder) :
    check rows cs send = none ↔ Identifies Row.agent (admitted rows cs) (send ∘ Row.input) := by
  simp only [check,List.findSome?_eq_none_iff,Option.map_eq_map,Option.map_eq_none_iff,List.find?_eq_none,
             collision,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,overlap_iff]
  constructor
  · rintro no r s z ⟨hr,p⟩ ⟨hs,q⟩ e
    exact Classical.byContradiction fun ne => no r hr s hs ⟨⟨ne,e⟩,z,p,q⟩
  · rintro ok r hr s hs ⟨⟨ne,e⟩,z,p,q⟩
    exact ne (ok r s z ⟨hr,p⟩ ⟨hs,q⟩ e)

theorem witness_correct (rows : List Row) (cs : List Nat) (send : Encoder) (r s : Row)
    (e : check rows cs send = some (r,s)) :
    admitted rows cs r (merge r s) ∧ admitted rows cs s (merge r s) ∧
    send r.input = send s.input ∧ r.agent ≠ s.agent := by
  obtain ⟨ls,x,rs,t,found,_⟩ := List.findSome?_eq_some_iff.mp e
  have hx : x ∈ rows := by rw [t]; simp
  cases u : rows.find? (collision cs send x) with
  | none => rw [u] at found; contradiction
  | some y =>
    rw [u] at found
    change some (x,y) = some (r,s) at found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found)
    have good := List.find?_some u
    simp only [collision,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,merge_correct] at good
    exact ⟨⟨hx,good.2.1⟩,⟨List.mem_of_find?_eq_some u,good.2.2⟩,good.1.2,good.1.1⟩

/- Constraint elimination. A vertex carries a free component name and a
   polarity. Every assignment to the remaining names gives a valid coloring. -/
section Elimination
variable {V : Type} [DecidableEq V]
abbrev Paint (V : Type) := V → Bool
abbrev Table (V : Type) := V → V × Bool
def paint (t : Table V) (f : Paint V) (v : V) := f (t v).1 ^^ (t v).2
def Good (es : List (V × V)) (g : Paint V) := ∀ e ∈ es, g e.1 ≠ g e.2

/-- Eliminate y by imposing the disequality between the two painted endpoints. -/
def link (t : Table V) (x y : V) (a b : Bool) : Table V := fun v =>
  let w := t v
  if w.1 = y then (x, (!(a ^^ b)) ^^ w.2) else w

omit [DecidableEq V] in
private theorem parity (a b i j : Bool) :
    (i ^^ a) ≠ (j ^^ b) ↔ j = (i ^^ (!(a ^^ b))) := by
  cases a <;> cases b <;> cases i <;> cases j <;> decide

def impose (t : Table V) (u v : V) : Option (Table V) :=
  let (x,a) := t u
  let (y,b) := t v
  if x = y then (if a = b then none else some t)
  else some (link t x y a b)

def Represents (o : Option (Table V)) (g : Paint V) : Prop :=
  ∃ t, o = some t ∧ ∃ f, g = paint t f

private theorem imposed (t : Table V) (u v : V) (g : Paint V) :
    Represents (impose t u v) g ↔ (∃ f, g = paint t f) ∧ g u ≠ g v := by
  generalize hx : t u = p at *
  obtain ⟨x,a⟩ := p
  generalize hy : t v = p at *
  obtain ⟨y,b⟩ := p
  simp only [impose,hx,hy]
  by_cases e : x = y
  · subst y
    by_cases ab : a = b
    · subst b
      simp [Represents]
      rintro f rfl
      simp [paint,hx,hy]
    · simp [ab,Represents]
      rintro f rfl
      simp [paint,hx,hy,ab]
  · simp only [ite_eq_right e,Represents,Option.some.injEq,exists_eq_left']
    constructor
    · rintro ⟨f,rfl⟩
      let d := !(a ^^ b)
      let f' := fun k => if k = y then f x ^^ d else f k
      have eq : paint (link t x y a b) f = paint t f' := by
        funext i
        by_cases k : (t i).1 = y <;> simp [paint,link,k,f',d]
      refine ⟨⟨f',eq⟩,?_⟩
      rw [eq]
      simp only [paint,hx,hy,parity]
      simp [f',d,e]
    · rintro ⟨⟨f,rfl⟩,ne⟩
      simp only [paint,hx,hy,parity] at ne
      refine ⟨f,?_⟩
      funext i
      by_cases k : (t i).1 = y
      · simp [paint,link,k,ne]
      · simp [paint,link,k]

def solve : List (V × V) → Option (Table V)
  | [] => some fun v => (v,false)
  | (u,v) :: es => (solve es).bind fun t => impose t u v

theorem solve_correct (es : List (V × V)) (g : Paint V) :
    Represents (solve es) g ↔ Good es g := by
  induction es with
  | nil =>
    refine ⟨fun _ e h => by simp at h, fun _ => ⟨_,rfl,g,?_⟩⟩
    funext i
    simp [paint]
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    have step : Good ((u,v)::es) g ↔ Good es g ∧ g u ≠ g v := by
      simp [Good, and_comm]
    rw [step, ← ih, solve]
    cases h : solve es with
    | none => simp [Represents]
    | some t =>
      simp only [Option.bind_some, imposed]
      simp [Represents]

end Elimination

abbrev Input := (Nat × Nat) × Bool

def edges (rows : List Row) (cs : List Nat) : List (Input × Input) :=
  rows.flatMap fun r =>
    (rows.filter fun s => r.agent != s.agent && overlap cs r s).map fun s => (r.input,s.input)

theorem edge_iff (rows : List Row) (cs : List Nat) (x y : Input) :
    (x,y) ∈ edges rows cs ↔ Edge Row.agent (admitted rows cs) Row.input x y := by
  simp only [edges,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,
    bne_iff_ne,overlap_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨r,hr,s,⟨hs,ne,z,p,q⟩,u,v⟩
    exact ⟨r,s,z,u,v,⟨hr,p⟩,⟨hs,q⟩,ne⟩
  · rintro ⟨r,s,z,u,v,⟨hr,p⟩,⟨hs,q⟩,ne⟩
    exact ⟨r,hr,s,⟨hs,ne,z,p,q⟩,u,v⟩

theorem synthesis (rows : List Row) (cs : List Nat) (code : Paint Input) :
    Represents (solve (edges rows cs)) code ↔
    Identifies Row.agent (admitted rows cs) (code ∘ Row.input) := by
  rw [solve_correct,coloring]
  constructor
  · exact fun good x y e => good (x,y) ((edge_iff rows cs x y).mpr e)
  · rintro sep ⟨x,y⟩ h
    exact sep x y ((edge_iff rows cs x y).mp h)

theorem impossible (rows : List Row) (cs : List Nat) :
    solve (edges rows cs) = none ↔
    ¬ ∃ code : Paint Input, Identifies Row.agent (admitted rows cs) (code ∘ Row.input) := by
  simp only [← synthesis, Represents]
  cases solve (edges rows cs) with
  | none => simp
  | some t =>
    rw [iff_false_intro (by simp : (some t : Option (Table Input)) ≠ none)]
    exact ⟨False.elim, fun h => h ⟨_,t,rfl,(fun _ => false),rfl⟩⟩

theorem generated (rows : List Row) (cs : List Nat) (t : Table Input)
    (h : solve (edges rows cs) = some t) :
    Identifies Row.agent (admitted rows cs) (paint t (fun _ => false) ∘ Row.input) :=
  (synthesis rows cs _).mp ⟨t,h,_,rfl⟩

def compiledBit (t : Table Input) : Encoder := fun x => (paint t (fun _ => false) x).toNat

theorem compiled_passes (rows : List Row) (cs : List Nat) (t : Table Input)
    (h : solve (edges rows cs) = some t) : check rows cs (compiledBit t) = none := by
  apply (check_correct rows cs _).mpr
  intro r s z p q e
  apply generated rows cs t h r s z p q
  let b := paint t (fun _ => false)
  change (b r.input).toNat = (b s.input).toNat at e
  change b r.input = b s.input
  cases i : b r.input <;> cases j : b s.input <;> simp_all

/- Executable examples. An omitted reading is unconstrained, not a hidden
   assumption that a collector happened to be honest. -/
def row (a b : Nat) (side : Bool) (n : Nat) : Row := ⟨(a,b),side,fun _ => some n⟩

def both (a b n : Nat) := [row a b false n, row a b true n]
def intact := both 1 2 11 ++ both 2 3 12 ++ both 3 1 13
def reversed := both 1 2 11 ++ both 2 1 11
def uncertain := intact ++ [row 1 2 false 13, row 2 3 false 11, row 3 1 false 12]
def bySlot : Encoder := fun x => x.2.toNat
def byParity : Encoder := fun x => caller x % 2

/-- All three reports have two candidates each. With the last three
    alternatives present no binary function of the broker's input suffices. -/
theorem two_candidates (r : Row) (z : Report) (hr : admitted uncertain [0] r z) :
    (z 0 = 11 ∧ (r.agent = 1 ∨ r.agent = 2)) ∨
    (z 0 = 12 ∧ (r.agent = 2 ∨ r.agent = 3)) ∨
    (z 0 = 13 ∧ (r.agent = 3 ∨ r.agent = 1)) := by
  obtain ⟨hr,f⟩ := hr
  simp [uncertain,intact,both] at hr
  rcases hr with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    have hz := f 0 (by simp) _ rfl <;>
    simp [row, Row.agent, Row.input, caller] at hz ⊢ <;> simp [hz]

def CanCall (rs : List Row) (z : Report) (a : Nat) :=
  ∃ r, admitted rs [0] r z ∧ r.agent = a

theorem exact_candidates (z : Report) (a : Nat) :
    (CanCall uncertain z a ↔ CanCall intact z a) ∧
    (CanCall intact z a ↔
      (z 0 = 11 ∧ (a = 1 ∨ a = 2)) ∨
      (z 0 = 12 ∧ (a = 2 ∨ a = 3)) ∨
      (z 0 = 13 ∧ (a = 3 ∨ a = 1))) := by
  have extend : CanCall intact z a → CanCall uncertain z a := by
    rintro ⟨r,⟨hr,p⟩,e⟩
    exact ⟨r,⟨List.mem_append_left _ hr,p⟩,e⟩
  have realize (x y n : Nat) (mem : ∀ b, row x y b n ∈ intact)
      (eq : z 0 = n) (who : a = x ∨ a = y) : CanCall intact z a := by
    have fit (b : Bool) : admitted intact [0] (row x y b n) z :=
      ⟨mem b, by simp [Fits,row,eq]⟩
    rcases who with e|e
    · exact ⟨_,fit false,e.symm⟩
    · exact ⟨_,fit true,e.symm⟩
  have first (b : Bool) : row 1 2 b 11 ∈ intact := by cases b <;> simp [intact,both]
  have second (b : Bool) : row 2 3 b 12 ∈ intact := by cases b <;> simp [intact,both]
  have third (b : Bool) : row 3 1 b 13 ∈ intact := by cases b <;> simp [intact,both]
  have back : CanCall uncertain z a → CanCall intact z a := by
    rintro ⟨r,hr,e⟩
    have cases' := two_candidates r z hr
    rw [e] at cases'
    rcases cases' with ⟨eq,w⟩ | ⟨eq,w⟩ | ⟨eq,w⟩
    · exact realize _ _ _ first eq w
    · exact realize _ _ _ second eq w
    · exact realize _ _ _ third eq w
  refine ⟨⟨back,extend⟩,?_,?_⟩
  · intro c
    obtain ⟨r,hr,rfl⟩ := extend c
    exact two_candidates r z hr
  · rintro (⟨eq,w⟩ | ⟨eq,w⟩ | ⟨eq,w⟩)
    · exact realize _ _ _ first eq w
    · exact realize _ _ _ second eq w
    · exact realize _ _ _ third eq w

theorem uncertain_impossible :
    ¬ ∃ code : Paint Input, Identifies Row.agent (admitted uncertain [0]) (code ∘ Row.input) :=
  (impossible uncertain [0]).mp rfl

example : check intact [0] bySlot = none := rfl
example : (check intact [0] byParity).isSome = true := rfl
example : (check reversed [0] bySlot).isSome = true := rfl
example : (solve (edges reversed [0])).isSome = true := rfl

def showTrial (rs : List Row) (cs : List Nat) (label : String) (f : Encoder) : IO Unit := do
  match check rs cs f with
  | none => IO.println s!"  {label} works"
  | some (r,s) =>
    let obs := cs.map (merge r s)
    IO.println s!"  {label} fails. Agents {r.agent} and {s.agent} can both yield {obs} with symbol {f r.input}."

def demo (title : String) (rs : List Row) (cs : List Nat) : IO Unit := do
  IO.println title
  showTrial rs cs "No extra signal" (fun _ => 0)
  showTrial rs cs "Agent ID mod 2" byParity
  showTrial rs cs "Slot bit" bySlot
  match solve (edges rs cs) with
  | none => IO.println "  No one-bit function of roster and slot works."
  | some t =>
    let f := compiledBit t
    showTrial rs cs "Computed bit" f
    for v in (rs.map Row.input).eraseDups do
      IO.println s!"    Roster {v.1}, agent {caller v} gets {f v}"

def parseLine (s : String) : Except String (Row × Nat) := do
  let a :: b :: slot :: cells := (s.splitOn " ").filter (· != "")
    | throw "Expected two agents, a slot and one or more reports per row."
  let some x := a.toNat? | throw "Use natural numbers for agent IDs."
  let some y := b.toNat? | throw "Use natural numbers for agent IDs."
  if x == y || (slot != "0" && slot != "1") then throw "Use distinct agents and slot 0 or 1."
  if cells.isEmpty || cells.length > 32 then throw "Use 1 to 32 report fields."
  let values ← cells.mapM fun v => do
    if v == "*" then return none
    let some n := v.toNat? | throw "Each field must be a natural number or *."
    return some n
  let data := values.toArray
  return (⟨(x,y),slot == "1",fun i => (data[i]?).join⟩,data.size)

def parse (txt : String) : Except String (List Row × List Nat) := do
  if txt.utf8ByteSize > 65536 then throw "Use a model of at most 64 KiB."
  let lines := ((txt.splitOn "\n").map (·.trimAscii.toString)).filter (· != "")
  if lines.isEmpty || lines.length > 64 then throw "Use 1 to 64 rows."
  let rs ← lines.mapM parseLine
  let n := (rs.head?.map Prod.snd).getD 0
  if rs.any (fun r => r.2 != n) then throw "Field counts must agree."
  return (rs.map Prod.fst, List.range n)

end Alias

open Alias in
def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    demo "Shared roster" intact [0]
    demo "Opposite order" reversed [0]
    demo "Uncertain roster" uncertain [0]
    return (0 : UInt32)
  | [path] =>
    try
      let p : System.FilePath := path
      let info ← p.metadata
      if info.type != .file || info.byteSize > 65536 then
        IO.eprintln "Expected a regular file of at most 64 KiB."
        return (2 : UInt32)
      let bytes ← IO.FS.withFile p .read fun h => h.read 65537
      if bytes.size.toUInt64 != info.byteSize then
        IO.eprintln "Incomplete or changing model file."
        return (2 : UInt32)
      let some txt := String.fromUTF8? bytes | do
        IO.eprintln "Expected UTF-8."
        return (2 : UInt32)
      match parse txt with
      | .ok (rs,cs) => demo "Supplied model" rs cs; return (0 : UInt32)
      | .error err => IO.eprintln err; return (2 : UInt32)
    catch _ =>
      IO.eprintln "Could not read the model."
      return (2 : UInt32)
  | _ => IO.eprintln "Usage: lean --run proofs/Alias.lean [model.txt]"; return (2 : UInt32)
