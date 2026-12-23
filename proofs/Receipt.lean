import Alias
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log

/- One request, a deterministic encoder and a fixed-length receipt.
   A word is a function from its bit positions to Bool. -/
namespace Alias

variable {A C : Type} [Fintype A] [Fintype C]

theorem shared_alphabet (n : 1 < Fintype.card A) :
    (∃ f : (A × A) × Bool → C, Identifies caller roster f) ↔ 2 ≤ Fintype.card C := by
  obtain ⟨x,y,xy⟩ := Fintype.one_lt_card_iff.mp n
  constructor
  · rintro ⟨f, ok⟩
    exact Fintype.one_lt_card_iff.mpr ⟨f ((x,y),false), f ((x,y),true),
      fun e => xy (ok ((x,y),false) ((x,y),true) (x,y) ⟨rfl,xy⟩ ⟨rfl,xy⟩ e)⟩
  · intro h
    obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := C)
      (Fintype.card_bool.symm ▸ h)
    exact ⟨enc ∘ Prod.snd, fun _ _ _ hp hq e => slot_works _ _ _ hp hq (enc.injective e)⟩

theorem drift_alphabet (n : 1 < Fintype.card A) :
    (∃ f : (A × A) × Bool → C, Identifies caller drift f) ↔ Fintype.card A ≤ Fintype.card C := by
  obtain ⟨x,y,xy⟩ := Fintype.one_lt_card_iff.mp n
  rw [alias_gap x y xy]
  constructor
  · rintro ⟨g,hg⟩
    exact Fintype.card_le_of_injective g (fun {_ _} => hg _ _)
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    exact ⟨e, fun _ _ eq => e.injective eq⟩

/-- Both necessary and sufficient, including the zero-bit case. -/
theorem receipt_bits (n : 1 < Fintype.card A) (b : Nat) :
    ((∃ f : (A × A) × Bool → Fin b → Bool, Identifies caller roster f) ↔ 1 ≤ b) ∧
    ((∃ f : (A × A) × Bool → Fin b → Bool, Identifies caller drift f) ↔
      Nat.clog 2 (Fintype.card A) ≤ b) := by
  rw [shared_alphabet n, drift_alphabet n, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  exact ⟨by simpa only [pow_one] using
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2) (n := 1) (m := b)), Iff.rfl⟩

omit [Fintype C] in
/-- Two different grants leave exactly the same dispatch evidence.
    No choice of receipt alphabet repairs a missing observation. -/
theorem hidden_grant {G H X Z : Type} (grant : H → G) (seen : H → X)
    (report : H → Z → Prop) (h k : H) (z : Z)
    (p : report h z) (q : report k z) (same : seen h = seen k) (diff : grant h ≠ grant k)
    (send : X → C) : ¬ Identifies grant report (send ∘ seen) :=
  fun ok => diff (ok h k z p q (congrArg send same))

end Alias
