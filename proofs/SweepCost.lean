import SweepPlan
import SweepHeap
import Mathlib.Data.Nat.Log

/-!
Abstract resource accounting for a streaming implementation of `Scan`.
A queue action is a push or pop. A local block consists of a constant
number of exact arithmetic operations and indexed accesses. The storage
measure counts live records and keeps a best time instead of a snapshot
list. It excludes machine representations and runtime overhead.
-/

namespace Sweep.Events

namespace Budget

/-- Sort initial scores, both event tags per item, final scores, and
the losses for returning a worst attack. Pad the last sort to n. -/
def sortKeys (n : ℕ) := n + 2*n + n + n

/-- Each sorted record incurs one push and one pop. The two dynamic
queues charge every removal, including stale entries. -/
def actions (n pushes pops : ℕ) := pushes + pops + 2 * sortKeys n

/-- Charge for setup, forming each sort key, initializing item states,
slope updates, repairs, one final check per batch, and root checks on
deletion. Each heap action has a base cost and one block per comparison
in the leftist meld. All queues have capacity at most 3n. -/
def work (n pushes pops changes swaps batches : ℕ) :=
  1 + sortKeys n + n + changes + swaps + batches + pops +
    actions n pushes pops * (2 * Nat.log 2 (3*n + 1) + 2)

/-- Item states, plan, worst attack, event buffer, sort queue, dynamic
queues (at most all entries ever inserted), and one summary. -/
def space (n pushes : ℕ) := n + n + n + 2*n + 2*n + pushes + 1

theorem charge (n : ℕ) : Nat.log 2 (3*n+1) ≤ Nat.log 2 (n+1) + 2 := by
  have bound : 3*n+1 ≤ (n+1)*2*2 := by omega
  apply (Nat.log_mono_right (b := 2) bound).trans
  rw [Nat.log_mul_base (by decide) (by omega), Nat.log_mul_base (by decide) (by omega)]

end Budget

open Budget

/-- Substitute the queue counts of a run. The exchange and batch
bounds follow from that run, including ties and zero input size. -/
theorem Scan.resources {n : ℕ} {w : Fin n → Curve} {s : Finset (Fin n)}
    {es : List (Fin n)} {snapshots : List (Finset (Fin n) × ℝ)}
    {pushes pops changes : ℕ}
    (run : Scan w s 0 (switches w) es snapshots)
    (pins : pushes ≤ n + changes) (pout : pops ≤ pushes) (ticks : changes ≤ 2*n) :
    actions n pushes pops ≤ 16*n ∧
    work n pushes pops changes es.length snapshots.length ≤
      110 * (n+1) * (Nat.log 2 (n+1) + 1) ∧
    space n pushes ≤ 10*n+1 := by
  have ⟨_, entrants, len⟩ := run.cost
  have groups := switch_bound w
  have keys : sortKeys n = 5*n := by unfold sortKeys; omega
  have acts : actions n pushes pops ≤ 16*n := by unfold actions; omega
  refine ⟨acts, ?_, ?_⟩
  · have unit : 2 * Nat.log 2 (3*n + 1) + 2 ≤ 6 * (Nat.log 2 (n+1) + 1) := by
      have := charge n
      omega
    have bound := Nat.mul_le_mul acts unit
    have rest : 1 + sortKeys n + n + changes + es.length + snapshots.length + pops ≤
        14 * (n+1) := by omega
    have pos : 1 ≤ Nat.log 2 (n+1) + 1 := by omega
    unfold work
    calc
      _ ≤ (14 * (n+1)) * (Nat.log 2 (n+1) + 1) +
          16*n * (6 * (Nat.log 2 (n+1) + 1)) :=
        Nat.add_le_add (rest.trans (Nat.le_mul_of_pos_right _ pos)) bound
      _ ≤ _ := by
        rw [← Nat.mul_assoc (16*n), ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
  · unfold space
    omega

end Sweep.Events

namespace Sweep.Heap
variable {α β : Type} [LinearOrder β] (key : α → β)

/-- Load every key once. The second component counts key comparisons. -/
def load : List α → Heap α × ℕ
  | [] => (empty, 0)
  | x :: xs =>
    let r := load xs
    let p := push key x r.1
    (p.1, r.2 + p.2)

def drain : ℕ → Heap α → List α × ℕ
  | 0, _ => ([], 0)
  | k+1, h =>
    match h.peek with
    | none => ([], 0)
    | some x =>
      let p := pop key h
      let r := drain k p.1
      (x :: r.1, p.2 + r.2)

def sort (xs : List α) : List α × ℕ :=
  let q := load key xs
  let r := drain key xs.length q.1
  (r.1, q.2 + r.2)

variable {cap : ℕ}
theorem load_spec (xs : List α) (size : xs.length ≤ cap) :
    Valid key (load key xs).1 ∧ (load key xs).1.items = ↑xs ∧
    (load key xs).2 ≤ xs.length * (2 * Nat.log 2 (cap+1) + 1) := by
  induction xs with
  | nil => simp [load, items, empty_valid]
  | cons x xs ih =>
    rw [List.length_cons] at size
    obtain ⟨v, eq, count⟩ := ih (by omega)
    have hcap : (load key xs).1.items.card ≤ cap := by rw [eq, Multiset.coe_card]; omega
    have cost := push_bound x v hcap
    obtain ⟨valid, hm⟩ := push_spec x v
    rw [load, List.length_cons, Nat.succ_mul]
    refine ⟨valid, ?_, Nat.add_le_add count cost⟩
    change (push key x (load key xs).1).1.items = _
    rw [hm, eq, Multiset.singleton_add]
    rfl

theorem drain_spec (k : ℕ) (h : Heap α) (v : Valid key h)
    (count : h.items.card = k) (size : k ≤ cap) :
    (drain key k h).1.Pairwise (fun x y => key x ≤ key y) ∧
    ↑(drain key k h).1 = h.items ∧
    (drain key k h).2 ≤ k * (2 * Nat.log 2 (cap+1) + 1) := by
  induction k generalizing h with
  | zero => simp [drain, Multiset.card_eq_zero.mp count]
  | succ k ih =>
    cases p : h.peek with
    | none => simp [peek_none p] at count
    | some x =>
      obtain ⟨valid, rest⟩ := pop_spec v p
      have keyMin := (peek_min v p).2
      have after : (pop key h).1.items.card = k := by
        rw [rest, Multiset.card_add, Multiset.card_singleton] at count
        omega
      obtain ⟨ordered, perm, cost⟩ := ih _ valid after (by omega)
      have root := pop_bound v (count.le.trans size)
      simp only [drain, p, List.pairwise_cons]
      refine ⟨⟨?_, ordered⟩, ?_, ?_⟩
      · intro y hy
        apply keyMin
        rw [rest, ← perm]
        exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))
      · rw [rest, ← perm, Multiset.singleton_add]
        rfl
      · rw [Nat.succ_mul, Nat.add_comm]
        exact Nat.add_le_add cost root

/-- The four sorts in the accounting can use the same queue as the sweep.
Equal scores retain their multiplicity. -/
theorem sort_spec (xs : List α) (size : xs.length ≤ cap) :
    (sort key xs).1.Perm xs ∧
    (sort key xs).1.Pairwise (fun x y => key x ≤ key y) ∧
    (sort key xs).2 ≤ 2 * xs.length * (2 * Nat.log 2 (cap+1) + 1) := by
  obtain ⟨valid, eq, loadCost⟩ := load_spec key xs size
  obtain ⟨ordered, perm, drainCost⟩ :=
    drain_spec key xs.length _ valid (by rw [eq, Multiset.coe_card]) size
  refine ⟨Multiset.coe_eq_coe.mp (perm.trans eq), ordered, ?_⟩
  rw [two_mul, Nat.add_mul]
  exact Nat.add_le_add loadCost drainCost

end Sweep.Heap

