module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPeelSolve

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Removal

open Components (graph consistent)
variable {G : V → V → Prop} {w : V} {f : V → Bool} {S T : Finset V}
    {l : Nat}

theorem all_colors (W : Type) [Fintype W] :
    Solves (fun v w : W ↦ v ≠ w) (2^Fintype.card W) := by
  classical
  refine ⟨univ,le_of_eq ?_,?_⟩
  · rw [card_univ,Fintype.card_fun,Fintype.card_bool]
  intro P good
  refine ⟨fun v ↦ decide (P v true),mem_univ _,?_⟩
  rintro v (_|_) h
  · exact decide_eq_false (fun on ↦ good v v on h rfl)
  exact decide_eq_true h

theorem coloring {W : Type} [Fintype W] (color : V → W)
    (proper : ∀ v w, G v w → color v ≠ color w) : Solves G (2^Fintype.card W) :=
  (all_colors W).pull color proper

theorem finite_colors (color : V → Fin d)
    (proper : ∀ v w, G v w → color v ≠ color w) : Solves G (2^d) := by
  simpa only [Fintype.card_fin] using coloring color proper

theorem quotient {W : Type} [Fintype W] {H : W → W → Prop} (color : V → W)
    (edge : ∀ v w, G v w → H (color v) (color w))
    (no : ∀ w, ¬ H w w) (light : Light H univ l) :
    Solves G (Fintype.card W*l+1) :=
  (light.solve no).pull color edge

theorem Solves.color (ok : Solves G l) :
    ∃ color : V → Fin l → Bool, ∀ v w, G v w → color v ≠ color w := by
  obtain ⟨D,le,use⟩ := ok
  obtain ⟨f,surj⟩ := PartialCover.enumerate D le
  refine ⟨fun v j ↦ f j v,?_⟩
  intro v w edge eq
  let P := fun u (b : Bool) ↦ u = if b then v else w
  have good : ∀ a b, P a true → P b false → G a b := by
    intro a b x y
    change a = v at x
    change b = w at y
    rwa [x,y]
  obtain ⟨g,mem,hit⟩ := use P good
  obtain ⟨j,rfl⟩ := surj g mem
  exact Bool.noConfusion ((hit v true rfl).symm.trans ((congrFun eq j).trans (hit w false rfl)))

end Removal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
