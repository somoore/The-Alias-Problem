import Alias

/-!
# Which grant records distinguish a delegation path?

I fix one request with n ordered hops and one selected grant per hop.
A history specifies the n+1 actors and the n grant choices. The reviewer
receives the actor list, a feasible report, and any retained hop records.
Records are trusted, correctly ordered and bound to the same request.

This is a statement about uniqueness in a supplied model. It does not
establish which executions are feasible, authenticate records, evaluate
policy, check scope attenuation or infer the originator's intent.
-/

set_option autoImplicit false

namespace Alias.HopGrants

variable {n : Nat} {H A G Z C R : Type}
variable (actors : H → Fin (n+1) → A) (grants : H → Fin n → G)
variable (report : H → Z → Prop)

/-- If two histories agree on all actors and can yield one common report,
    no deterministic function of those actors can recover a hidden choice.
    Even the complete actor list can be included in the receipt. -/
theorem hidden_hop (h k : H) (z : Z) (i : Fin n)
    (hz : report h z) (kz : report k z)
    (same : actors h = actors k) (diff : grants h i ≠ grants k i)
    (send : (Fin (n+1) → A) → C) :
    ¬ Identifies grants report (send ∘ actors) := by
  intro ok
  exact diff (congrFun (ok h k z hz kz (congrArg send same)) i)

/-- If each hop's own record suffices alongside the actors and report,
    then the joint record determines the entire grant sequence. -/
theorem compose (mark : H → Fin n → R)
    (localOK : ∀ i, Identifies (fun h => grants h i) report
      (fun h => (actors h, mark h i))) :
    Identifies grants report (fun h => (actors h, mark h)) := by
  intro h k z hz kz same
  funext i
  exact localOK i h k z hz kz
    (congrArg (fun p => (p.1, p.2 i)) same)

/-- Each retained record carries its hop index. The retention set is fixed. -/
def view (mark : H → Fin n → R) (keep : Fin n → Prop) (h : H) :=
  (actors h, fun i : {j : Fin n // keep j} => mark h i.val)

/-- A retention set suffices exactly when it separates every conflicting pair.
    A mark at one hop can reveal a choice made elsewhere. -/
theorem selected_iff (mark : H → Fin n → R) (keep : Fin n → Prop) :
    Identifies grants report (view actors mark keep) ↔
    ∀ h k z, report h z → report k z → actors h = actors k →
      grants h ≠ grants k → ∃ i, keep i ∧ mark h i ≠ mark k i := by
  constructor
  · intro ok h k z hz kz same diff
    apply Classical.byContradiction
    intro miss
    apply diff
    apply ok h k z hz kz
    apply Prod.ext same
    funext i
    exact Classical.byContradiction fun ne => miss ⟨i.val, i.property, ne⟩
  · intro separate h k z hz kz eq
    apply Classical.byContradiction
    intro diff
    obtain ⟨i, kept, ne⟩ := separate h k z hz kz (congrArg Prod.fst eq) diff
    exact ne (congrFun (congrArg Prod.snd eq) ⟨i, kept⟩)

namespace TwoHops

/- A person authorizes an agent to delegate a read. The agent selects
   either a support grant (false) or a scheduled-job grant (true) for
   the same worker. Both histories yield the same file-read report (). -/
inductive Actor where | person | agent | worker
inductive Grant where | delegateRead | support | scheduled

def chain (_ : Bool) (j : Fin 3) : Actor :=
  if j = 0 then .person else if j = 1 then .agent else .worker

def choices (scheduled : Bool) (i : Fin 2) : Grant :=
  if i = 0 then .delegateRead else if scheduled then .scheduled else .support

def readReport (_ : Bool) (_ : Unit) : Prop := True

/-- At hop 0 the choice is fixed. At hop 1 the decision point records
    which of its two grants it used. No grant is inferred from actor names. -/
def bit (scheduled : Bool) (i : Fin 2) : Bool :=
  if i = 1 then scheduled else false

theorem actors_alone_fail (send : (Fin 3 → Actor) → C) :
    ¬ Identifies choices readReport (send ∘ chain) :=
  hidden_hop chain choices readReport false true () 1
    trivial trivial rfl (by simp [choices]) send

/-- Among these two available fields, keeping the second is necessary
    and sufficient. The first can be omitted. Indices start at zero. -/
theorem keep_second_iff (keep : Fin 2 → Prop) :
    Identifies choices readReport (view chain bit keep) ↔ keep 1 := by
  rw [selected_iff]
  constructor
  · intro separate
    have diff : choices false ≠ choices true := by
      intro eq
      have bad := congrFun eq 1
      simp [choices] at bad
    obtain ⟨i, kept, ne⟩ := separate false true () trivial trivial rfl diff
    by_cases e : i = 1
    · exact e ▸ kept
    · exact False.elim (ne (by simp [bit, e]))
  · intro kept h k _ _ _ _ diff
    refine ⟨1, kept, ?_⟩
    intro eq
    exact diff (congrArg choices (by simpa [bit] using eq))

theorem second_bit_suffices :
    Identifies choices readReport (view chain bit (fun i => i = 1)) :=
  (keep_second_iff _).mpr rfl

end TwoHops

#print axioms hidden_hop
#print axioms compose
#print axioms selected_iff
#print axioms TwoHops.actors_alone_fail
#print axioms TwoHops.keep_second_iff
#print axioms TwoHops.second_bit_suffices

end Alias.HopGrants
