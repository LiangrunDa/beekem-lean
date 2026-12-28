module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPeelSet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Removal

open Components (graph consistent)
variable {G : V → V → Prop} {w : V} {f : V → Bool} {S T : Finset V}
    {l : Nat}

variable [Fintype V] (c : V)

def star (v w : V) := v ≠ w ∧ (v = c ∨ w = c)

def instanceAt (v : V) (b : Bool) (x : V × V) :=
  star c x.1 x.2 ∧ v = if b then x.1 else x.2

theorem star_graph : graph (instanceAt c) univ 0 = star c := by
  funext v w
  apply propext
  rw [Components.exact_graph]
  constructor
  · rintro ⟨⟨a,b⟩,_,⟨edge,ev⟩,_,ew⟩
    change v = a at ev
    change w = b at ew
    subst v w
    exact edge
  intro h
  exact ⟨(v,w),mem_univ _,⟨h,rfl⟩,h,rfl⟩

theorem star_thin : Thin (instanceAt c) univ 0 2 := by
  classical
  apply via_set {c}
  · rw [star_graph]
    refine ⟨fun _ ↦ 0,fun v w a b edge ↦ ?_⟩
    exact (edge.2.elim (fun h ↦ a (mem_singleton.mpr h))
      (fun h ↦ b (mem_singleton.mpr h))).elim
  · rw [star_graph]
    exact fun v h ↦ h.1 rfl
  simp

theorem star_block : Components.block (graph (instanceAt c) univ 0) c = univ := by
  rw [star_graph]
  ext v
  rw [Components.mem_block,iff_true_intro (mem_univ v),iff_true]
  by_cases eq : v = c
  · subst v
    exact ⟨.refl,.refl⟩
  exact ⟨.single ⟨Ne.symm eq,.inl rfl⟩,.single ⟨eq,.inr rfl⟩⟩

theorem star_limit (ok : Components.Compact (instanceAt c) univ 0 l) :
    2^Fintype.card V ≤ l := by
  have bound := (ok c).2
  rwa [star_block,card_univ] at bound

end Removal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
