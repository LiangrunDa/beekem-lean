module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBlockWire

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Removal

open Components (graph consistent)
variable {G : V → V → Prop} {w : V} {f : V → Bool} {S T : Finset V}
    {l : Nat}

def side (G : V → V → Prop) (v : V) (b : Bool) (w : V) :=
  if b then G v w else G w v

noncomputable def neighbors (G : V → V → Prop) (S : Finset V) (v : V) (b : Bool) : Finset V := by
  classical
  exact S.filter fun w ↦ w ≠ v ∧ side G v b w

theorem mem_neighbors : w ∈ neighbors G S v b ↔ w ∈ S ∧ w ≠ v ∧ side G v b w := by
  classical
  simp only [neighbors,mem_filter]

def Light (G : V → V → Prop) (S : Finset V) (l : Nat) :=
  ∀ T ⊆ S, T.Nonempty → ∃ v ∈ T, ∃ b, 2^(neighbors G T v b).card ≤ l

theorem Light.weaken (ok : Light G S l) (sub : T ⊆ S) : Light G T l :=
  fun _ h ↦ ok _ (h.trans sub)

theorem Light.mono {G' : V → V → Prop} (ok : Light G S l) (le : ∀ v w, G' v w → G v w) :
    Light G' S l := by
  intro T sub some
  obtain ⟨v,mem,b,few⟩ := ok T sub some
  refine ⟨v,mem,b,(Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_card ?_)).trans few⟩
  intro w hw
  obtain ⟨m,ne,edge⟩ := mem_neighbors.mp hw
  refine mem_neighbors.mpr ⟨m,ne,?_⟩
  cases b
  · exact le w v edge
  exact le v w edge

def respects (R : V → Bool → X → Prop) (G : V → V → Prop) (x : X) :=
  ∀ v w, R v true x → R w false x → G v w

def matchesOn (R : V → Bool → X → Prop) (S : Finset V) (f : V → Bool) (x : X) :=
  ∀ v ∈ S, ∀ b, R v b x → f v = b

theorem different (good : consistent R x) (on : R v b x) : ¬ R v (!b) x := by
  cases b
  · exact fun h ↦ good v h on
  exact good v on

theorem opposite (adj : respects R G x) (on : R v b x) (off : R w (!b) x) : side G v b w := by
  cases b
  · exact adj w v off on
  exact adj v w on off

end Removal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
