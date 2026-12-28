module

public import Proofs.BeeKEM.Security.PhaseOpeningRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Opening

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace PublicRule

open Wide.Select.Common.Pack

variable {U : Type} {d : Option Nat} {u y : U} {r z : Query U}
    {log : List (Query U)} {j₀ : Nat} {flag : Bool}

variable {st v : Syntax.State U}

def assigned (st : Syntax.State U) : View := st.elim ∅ Public.Group.seen

def Agrees (st : Syntax.State U) (g : DAG) : Prop :=
  ∀ j ∈ assigned st, g.past j = (Syntax.dag st).past j

structure Keeps (st v : Syntax.State U) : Prop where
  grows : assigned st ⊆ assigned v
  graph : Agrees st (Syntax.dag v)

theorem Keeps.refl (st : Syntax.State U) : Keeps st st :=
  ⟨Finset.Subset.refl _, fun _ _ ↦ rfl⟩

theorem Keeps.back (h : Keeps st v) (ok : Agrees v g) : Agrees st g :=
  fun j hj ↦ (ok j (h.grows hj)).trans (h.graph j hj)

variable [DecidableEq U]

theorem Keeps.publish (g : Public.Group U Syntax.UnitSuite) (x : U)
    (m : Message U Syntax.UnitSuite) : Keeps (some g) (some (g.publish x m)) :=
  ⟨Finset.subset_insert _ _, (g.unchanged x m).past⟩

theorem preserves (st : Syntax.State U) (r : Request U) :
    Keeps st (Syntax.step st r).state := by
  rcases st with _ | a
  · exact ⟨Finset.empty_subset _,fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  cases r with
  | add | remove | update =>
    simp only [Syntax.step,Syntax.ordinary]
    split
    · exact Keeps.publish ..
    · exact Keeps.refl _
  | create _ xs => cases xs <;> exact Keeps.refl _
  | deliver =>
    simp only [Syntax.step,Syntax.ordinary,Public.Group.deliver]
    split
    · exact Keeps.refl _
    · split
      · split
        · exact ⟨Finset.Subset.refl _,fun _ _ ↦ rfl⟩
        · exact Keeps.refl _
      · exact Keeps.refl _
  | _ => exact Keeps.refl _

theorem update_assigned (st : Syntax.State U) (r : Request U)
    (hit : r.record (Syntax.step st r) = .update u j₀) (pos : 0 < j₀) :
    j₀ ∈ assigned (Syntax.step st r).state := by
  cases r with
  | update a =>
    obtain ⟨rfl,rfl⟩ := Query.update.inj hit
    cases st with
    | none => exact (Nat.lt_irrefl 0 pos).elim
    | some a =>
      simp only [Syntax.step,Syntax.ordinary] at pos ⊢
      split at pos
      · rename_i yes
        rw [ite_eq_left yes]
        exact Finset.mem_insert_self ..
      · exact (Nat.lt_irrefl 0 pos).elim
  | _ => contradiction

theorem allows_final (r : Request U) (ok : Agrees (Syntax.step st r).state g)
    (check : allows u d (Syntax.dag (Syntax.step st r).state) log
      (r.record (Syntax.step st r)) = true) :
    allows u d g log (r.record (Syntax.step st r)) = true := by
  rw [allows,Bool.and_eq_true] at check ⊢
  refine ⟨?_,check.2⟩
  have now := check.1
  cases h : r.record (Syntax.step st r) with
  | update a j =>
    by_cases pos : 0 < j
    · rw [sender,ok j (update_assigned _ _ h pos)]
      rw [h] at now
      exact now
    simp [sender,Nat.eq_zero_of_not_pos pos]
  | _ => rfl

theorem agrees {b : Syntax.Branch U} {t : Transcript U} (hit : t ∈ b.records st) :
    Agrees st t.dag := by
  induction b generalizing st t with
  | stop =>
    rw [Syntax.Branch.records,List.mem_singleton] at hit
    subst t
    exact fun _ _ ↦ rfl
  | ask r _ _ ih =>
    rw [Syntax.Branch.records] at hit
    obtain ⟨i,_,chosen⟩ := List.mem_flatMap.mp hit
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp chosen
    exact (preserves st r).back (ih i (t := y) mem)

end PublicRule

end Opening
end Proofs.BeeKEM.Security.Live.Phase
