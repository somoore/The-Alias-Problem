import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Nat.Log

/-!
A leftist minimum queue for the sweep. Keys need not be distinct. A maximum
queue uses the opposite order. The cost returned with each operation counts
key comparisons. A nonterminal meld step also compares two cached ranks,
constructs one node, and has one recursive call.
-/

namespace Sweep

inductive Heap (α : Type) where
  | empty
  | node (rank : ℕ) (value : α) (left right : Heap α)

namespace Heap

variable {α β : Type}

def rank : Heap α → ℕ
  | empty => 0
  | node r _ _ _ => r

def peek : Heap α → Option α
  | empty => none
  | node _ x _ _ => some x

def items : Heap α → Multiset α
  | empty => 0
  | node _ x a b => {x} + a.items + b.items

private def spine : Heap α → ℕ
  | empty => 0
  | node _ _ _ b => b.spine + 1

variable [LinearOrder β] (key : α → β)

def Valid : Heap α → Prop
  | empty => True
  | node r x a b =>
    Valid a ∧ Valid b ∧ b.rank ≤ a.rank ∧ r = b.rank + 1 ∧
    ∀ y ∈ a.items + b.items, key x ≤ key y

private def join (x : α) (a b : Heap α) : Heap α :=
  if a.rank < b.rank then node (a.rank + 1) x b a
  else node (b.rank + 1) x a b

def meld : Heap α → Heap α → Heap α × ℕ
  | empty, b => (b, 0)
  | a, empty => (a, 0)
  | node r x a b, node s y c d =>
    if key x ≤ key y then
      let z := meld b (node s y c d)
      (join x a z.1, z.2 + 1)
    else
      let z := meld (node r x a b) d
      (join y c z.1, z.2 + 1)
termination_by a b => a.spine + b.spine
decreasing_by all_goals simp only [spine]; omega

def push (x : α) (h : Heap α) : Heap α × ℕ :=
  meld key (node 1 x empty empty) h

def pop : Heap α → Heap α × ℕ
  | empty => (empty, 0)
  | node _ _ a b => meld key a b

variable {key} {h k : Heap α} {x : α} {cap : ℕ}

theorem empty_valid : Valid key empty := trivial

theorem rank_bound (v : Valid key h) : h.rank ≤ Nat.log 2 (h.items.card + 1) := by
  apply Nat.le_log_of_pow_le (by decide)
  induction h with
  | empty => simp [rank, items]
  | node r x a b ia ib =>
    obtain ⟨va, vb, le, rfl, _⟩ := v
    have ha := (Nat.pow_le_pow_right (by decide : 0 < 2) le).trans (ia va)
    have hb := ib vb
    rw [rank, Nat.pow_succ, items, Multiset.card_add, Multiset.card_add, Multiset.card_singleton]
    omega

private theorem join_spec {a b : Heap α} (va : Valid key a) (vb : Valid key b)
    (good : ∀ y ∈ a.items + b.items, key x ≤ key y) :
    Valid key (join x a b) ∧ (join x a b).items = {x} + a.items + b.items := by
  unfold join
  split
  · rename_i lt
    exact ⟨⟨vb, va, lt.le, rfl, by rwa [add_comm]⟩, by rw [items]; ac_rfl⟩
  · rename_i ge
    exact ⟨⟨va, vb, le_of_not_gt ge, rfl, good⟩, rfl⟩

theorem peek_min (v : Valid key h) (p : h.peek = some x) :
    x ∈ h.items ∧ ∀ y ∈ h.items, key x ≤ key y := by
  cases h with
  | empty => simp [peek] at p
  | node r z a b =>
    simp only [peek, Option.some.injEq] at p
    subst z
    refine ⟨by simp [items], ?_⟩
    intro y hy
    rw [items, add_assoc, Multiset.mem_add] at hy
    rcases hy with hy | hy
    · exact le_of_eq (congrArg key (Multiset.mem_singleton.mp hy).symm)
    · exact v.2.2.2.2 y hy

theorem peek_none (p : h.peek = none) : h.items = 0 := by
  cases h with
  | empty => rfl
  | node => simp [peek] at p

/-- Melding preserves every entry, including duplicates. Only right
    subtrees are used in recursive calls. -/
theorem meld_spec (vh : Valid key h) (vk : Valid key k) :
    Valid key (meld key h k).1 ∧
    (meld key h k).1.items = h.items + k.items ∧
    (meld key h k).2 ≤ h.rank + k.rank := by
  induction h, k using meld.induct key with
  | case1 b => simp [meld, items, vk]
  | case2 a _ => simp [meld, items, vh]
  | case3 r x a b s y c d le ih =>
    obtain ⟨vo, eo, bo⟩ := ih vh.2.1 vk
    have low := (peek_min vk (x := y) rfl).2
    have good : ∀ z ∈ a.items + (meld key b (node s y c d)).1.items, key x ≤ key z := by
      rw [eo, ← add_assoc]
      intro z hz
      exact (Multiset.mem_add.mp hz).elim (vh.2.2.2.2 z) (fun j => le.trans (low z j))
    obtain ⟨valid, contents⟩ := join_spec vh.1 vo good
    rw [meld, ite_eq_left le]
    refine ⟨valid, ?_, ?_⟩
    · change (join x a (meld key b (node s y c d)).1).items = _
      rw [contents, eo, items.eq_2 r x a b, ← add_assoc]
    · change (meld key b (node s y c d)).2 + 1 ≤ r + (node s y c d).rank
      have hr := vh.2.2.2.1
      omega
  | case4 r x a b s y c d lt ih =>
    obtain ⟨vo, eo, bo⟩ := ih vh vk.2.1
    have low := (peek_min vh (x := x) rfl).2
    have good : ∀ z ∈ c.items + (meld key (node r x a b) d).1.items, key y ≤ key z := by
      rw [eo, add_comm (node r x a b).items, ← add_assoc]
      intro z hz
      exact (Multiset.mem_add.mp hz).elim (vk.2.2.2.2 z)
        (fun j => (le_of_not_ge lt).trans (low z j))
    obtain ⟨valid, contents⟩ := join_spec vk.1 vo good
    rw [meld, ite_eq_right lt]
    refine ⟨valid, ?_, ?_⟩
    · change (join y c (meld key (node r x a b) d).1).items = _
      rw [contents, eo, items.eq_2 s y c d]
      ac_rfl
    · change (meld key (node r x a b) d).2 + 1 ≤ (node r x a b).rank + s
      have hs := vk.2.2.2.1
      omega

private theorem one_valid (x : α) : Valid key (node 1 x empty empty) :=
  ⟨trivial, trivial, le_rfl, rfl, by simp [items]⟩

theorem push_spec (x : α) (v : Valid key h) :
    Valid key (push key x h).1 ∧ (push key x h).1.items = {x} + h.items := by
  obtain ⟨good, eq, _⟩ := meld_spec (one_valid x) v
  exact ⟨good, by simpa only [push, items, add_zero] using eq⟩

theorem pop_spec (v : Valid key h) (p : h.peek = some x) :
    Valid key (pop key h).1 ∧ h.items = {x} + (pop key h).1.items := by
  cases h with
  | empty => simp [peek] at p
  | node r z a b =>
    simp only [peek, Option.some.injEq] at p
    subst z
    obtain ⟨good, eq, _⟩ := meld_spec v.1 v.2.1
    exact ⟨good, by rw [items, pop, eq, add_assoc]⟩

theorem push_bound (x : α) (v : Valid key h) (hc : h.items.card ≤ cap) :
    (push key x h).2 ≤ 2 * Nat.log 2 (cap + 1) + 1 := by
  have cost := (meld_spec (one_valid x) v).2.2
  have hr := (rank_bound v).trans (Nat.log_mono_right (Nat.add_le_add_right hc 1))
  change (push key x h).2 ≤ 1 + h.rank at cost
  omega

theorem pop_bound (v : Valid key h) (hc : h.items.card ≤ cap) :
    (pop key h).2 ≤ 2 * Nat.log 2 (cap + 1) + 1 := by
  cases h with
  | empty => simp [pop]
  | node r x a b =>
    rw [items, Multiset.card_add, Multiset.card_add] at hc
    have ha := (rank_bound v.1).trans (Nat.log_mono_right
      (show a.items.card + 1 ≤ cap + 1 by omega))
    have hb := (rank_bound v.2.1).trans (Nat.log_mono_right
      (show b.items.card + 1 ≤ cap + 1 by omega))
    exact (meld_spec v.1 v.2.1).2.2.trans (by omega)

end Heap
end Sweep

