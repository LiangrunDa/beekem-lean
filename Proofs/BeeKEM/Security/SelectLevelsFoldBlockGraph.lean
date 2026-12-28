module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBlockMerge

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Components

open Relation (ReflTransGen)
variable {G : V → V → Prop} {u w : V} {f : V → Bool} {C : V → Finset (V → Bool)}
    {l : Nat}

noncomputable def together (R : V → Bool → X → Prop) (A : Finset X) (v w : V) : Finset X :=
  child R (child R A v true) w false

theorem together_iff : x ∈ together R A v w ↔ x ∈ A ∧ R v true x ∧ R w false x := by
  simp only [together,mem_child,and_assoc]

def graph (R : V → Bool → X → Prop) (A : Finset X) (e : Nat) (v w : V) :=
  e < (together R A v w).card

theorem exact_graph : graph R A 0 v w ↔ ∃ x ∈ A, R v true x ∧ R w false x := by
  simp only [graph,card_pos,Finset.Nonempty,together_iff]

theorem no_exceptions (R : V → Bool → X → Prop) (A : Finset X) :
    exceptions R A (graph R A 0) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨mem,no⟩ := exceptional.mp hx
  exact no (fun _ _ a b ↦ .single (exact_graph.mpr ⟨x,mem,a,b⟩))

theorem rare_edges [Fintype V] (R : V → Bool → X → Prop) (A : Finset X) (e : Nat) :
    (exceptions R A (graph R A e)).card ≤ Fintype.card V ^ 2 * e := by
  classical
  let F := fun p : V × V ↦ if graph R A e p.1 p.2 then ∅ else together R A p.1 p.2
  have small (p : V × V) : (F p).card ≤ e := by
    unfold F
    split
    · exact Nat.zero_le _
    next h => exact not_lt.mp h
  have sub : exceptions R A (graph R A e) ⊆ univ.biUnion F := by
    intro x h
    obtain ⟨mem,no⟩ := exceptional.mp h
    unfold agrees at no
    push Not at no
    obtain ⟨v,w,a,b,bad⟩ := no
    have off : ¬ graph R A e v w := fun yes ↦ bad (.single yes)
    refine mem_biUnion.mpr ⟨(v,w),mem_univ _,?_⟩
    simp only [F,ite_eq_right off,together_iff]
    exact ⟨mem,a,b⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul univ F e
    (fun p _ ↦ small p)).trans_eq ?_)
  rw [card_univ,Fintype.card_prod,sq]

end Components

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
