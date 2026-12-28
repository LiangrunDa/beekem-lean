module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoState

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

abbrev Layout (U : Type) := U → State

namespace Layout

variable {a b : Layout U} {ms : List (Message U P)}

noncomputable def one (a : Layout U) (z : Message U P) (x : U) : State := by
  classical
  exact match z with
  | .add y _ => if x = y then (a x).join else if (a y).member then a x else (a x).consume
  | .remove y _ => if x = y then (a x).drop else a x
  | .update .. => a x

noncomputable def pass (a : Layout U) (ms : List (Message U P)) := ms.foldl one a

def Before (a b : Layout U) := ∀ x, State.Before (a x) (b x)

omit [DecidableEq U] in
theorem Before.refl (a : Layout U) : Before a a := fun _ ↦ State.Before.refl _

omit [DecidableEq U] in
theorem Before.trans {c : Layout U} (ab : Before a b) (bc : Before b c) : Before a c :=
  fun x ↦ (ab x).trans (bc x)

theorem Before.one (h : Before a b) (z : Message U P) :
    Before (Layout.one a z) (Layout.one b z) := by
  classical
  intro x
  cases z with
  | add y =>
    simp only [Layout.one]
    by_cases eq : x = y
    · rw [ite_eq_left eq,ite_eq_left eq]
      exact (h x).join
    rw [ite_eq_right eq,ite_eq_right eq]
    by_cases yes : (a y).member
    · rw [ite_eq_left yes,ite_eq_left ((h y).present yes)]
      exact h x
    rw [ite_eq_right yes]
    split
    · exact (h x).consume_left
    · exact (h x).consume
  | remove y =>
    simp only [Layout.one]
    split
    · exact ⟨(h x).free,id,id,fun _ _ bad ↦ bad.elim⟩
    · exact h x
  | update => exact h x

theorem Before.pass (h : Before a b) (ms : List (Message U P)) :
    Before (Layout.pass a ms) (Layout.pass b ms) := by
  induction ms generalizing a b with
  | nil => exact h
  | cons m ms ih => exact ih (h.one m)

theorem recent_step (z : Message U P) (h : (a x).Recent) : (one a z x).Recent := by
  classical
  cases z with
  | add =>
    simp only [one]
    split_ifs
    · exact h.join
    · exact h
    · exact h.consume
  | remove =>
    simp only [one]
    split
    · exact fun _ no ↦ no.elim
    · exact h
  | update => exact h

theorem recent_pass (a : Layout U) (h : (a x).Recent ∨ x ∈ ms.filterMap Message.removed) :
    (pass a ms x).Recent := by
  induction ms generalizing a with
  | nil => exact h.resolve_right (by simp)
  | cons z ms ih =>
    apply ih
    rcases h with recent | mem
    · exact .inl (recent_step z recent)
    obtain ⟨w,hw,rem⟩ := List.mem_filterMap.mp mem
    rcases List.mem_cons.mp hw with rfl|mem
    · cases w with
      | remove y =>
        have hy := Option.some.inj (show some y = some x from rem)
        subst y
        left
        simp only [one,↓reduceIte]
        exact fun _ no ↦ no.elim
      | _ => contradiction
    exact .inr (List.mem_filterMap.mpr ⟨w,mem,rem⟩)

end Layout

end Proofs.BeeKEM.Security.Proximity
