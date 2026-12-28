module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPeelCover

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Removal

open Components (graph consistent)
variable {G : V → V → Prop} {w : V} {f : V → Bool} {S T : Finset V}
    {l : Nat}

variable [Fintype V]

def Thin (R : V → Bool → X → Prop) (A : Finset X) (e l : Nat) :=
  (∀ v, ¬ graph R A e v v) ∧ Light (graph R A e) univ l

theorem errors (R : V → Bool → X → Prop) (A : Finset X) (e : Nat) :
    ∃ B : Finset X, B.card ≤ Fintype.card V ^ 2 * e ∧
      ∀ x ∈ A, x ∉ B → respects R (graph R A e) x := by
  classical
  let F := fun p : V × V ↦
    if graph R A e p.1 p.2 then ∅ else Components.together R A p.1 p.2
  have small (p : V × V) : (F p).card ≤ e := by
    unfold F
    split
    · exact Nat.zero_le _
    next h => exact not_lt.mp h
  refine ⟨univ.biUnion F,(card_biUnion_le_card_mul univ F e (fun p _ ↦ small p)).trans_eq ?_,?_⟩
  · rw [card_univ,Fintype.card_prod,sq]
  intro x mem out v w a b
  by_contra bad
  apply out
  refine mem_biUnion.mpr ⟨(v,w),mem_univ _,?_⟩
  simp only [F,ite_eq_right bad,Components.together_iff]
  exact ⟨mem,a,b⟩

theorem Thin.cover (ok : Thin R A e l) :
    ∃ D : Finset (V → Bool), D.card ≤ Fintype.card V * l + 1 ∧
      (missed R A D).card ≤ Fintype.card V ^ 2 * e := by
  obtain ⟨D,le,use⟩ := ok.2.full R
  obtain ⟨B,few,adj⟩ := errors R A e
  refine ⟨D,le,(card_le_card ?_).trans few⟩
  intro x h
  obtain ⟨mem,no⟩ := mem_missed.mp h
  by_contra out
  have good := adj x mem out
  exact no (use x (fun v a b ↦ ok.1 v (good v v a b)) good)

end Removal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
