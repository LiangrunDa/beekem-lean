module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPeelStar

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Removal

open Components (graph consistent)
variable {G : V → V → Prop} {w : V} {f : V → Bool} {S T : Finset V}
    {l : Nat}

def Solves (G : V → V → Prop) (l : Nat) :=
  ∃ D : Finset (V → Bool), D.card ≤ l ∧ ∀ P : V → Bool → Prop,
    (∀ v w, P v true → P w false → G v w) → ∃ f ∈ D, ∀ v b, P v b → f v = b

theorem Solves.mono {G' : V → V → Prop} {l' : Nat} (ok : Solves G l)
    (sub : ∀ v w, G' v w → G v w) (pay : l ≤ l') : Solves G' l' := by
  obtain ⟨D,le,use⟩ := ok
  exact ⟨D,le.trans pay,fun P good ↦ use P (fun v w a b ↦ sub v w (good v w a b))⟩

theorem Solves.no_loop (ok : Solves G l) (v : V) : ¬ G v v := by
  obtain ⟨_,_,use⟩ := ok
  intro h
  obtain ⟨f,_,both⟩ := use (fun w _ ↦ v = w) (by rintro _ _ rfl rfl; exact h)
  exact Bool.noConfusion ((both v true rfl).symm.trans (both v false rfl))

theorem Solves.pull {W : Type} {H : W → W → Prop} (ok : Solves H l)
    (color : V → W) (edge : ∀ v w, G v w → H (color v) (color w)) :
    Solves G l := by
  classical
  obtain ⟨D,cheap,use⟩ := ok
  refine ⟨D.image (fun f ↦ f ∘ color),card_image_le.trans cheap,?_⟩
  intro P good
  let Q := fun a b ↦ ∃ v, color v = a ∧ P v b
  have valid : ∀ a b, Q a true → Q b false → H a b := by
    rintro _ _ ⟨v,rfl,y⟩ ⟨w,rfl,n⟩
    exact edge _ _ (good v w y n)
  obtain ⟨f,hf,ok⟩ := use Q valid
  exact ⟨_,mem_image_of_mem _ hf,fun v b h ↦ ok _ b ⟨v,rfl,h⟩⟩

variable [Fintype V]

theorem Light.solve (light : Light G univ l) (no : ∀ v, ¬ G v v) :
    Solves G (Fintype.card V*l+1) := by
  let test := fun v b (P : V → Bool → Prop) ↦ P v b
  obtain ⟨D,le,use⟩ := light.full test
  exact ⟨D,le,fun P good ↦ use P (fun v on off ↦ no v (good v v on off)) good⟩

theorem Solves.cover (ok : Solves (graph R A e) l) :
    ∃ D : Finset (V → Bool), D.card ≤ l ∧ (missed R A D).card ≤ Fintype.card V ^ 2 * e := by
  obtain ⟨D,le,use⟩ := ok
  obtain ⟨B,few,adj⟩ := errors R A e
  refine ⟨D,le,(card_le_card ?_).trans few⟩
  intro x h
  obtain ⟨mem,no⟩ := mem_missed.mp h
  exact by_contra fun out ↦ no (use (fun v b ↦ R v b x) (adj x mem out))

end Removal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
