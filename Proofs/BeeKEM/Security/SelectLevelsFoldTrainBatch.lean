module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTrainLength

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Portions

variable {X V : Type} {A B : Finset X} {D : Finset V} {x y : X} {v w : V}
    {ok : X → V → Prop} {c f : X → Option V} {e n m l : Nat}

namespace Training

variable {J : Type} {π : X → J} {j : J} {t : Fin l → J}

variable {d : Nat}

noncomputable def reject (π : X → J) (A : Finset X) (c : X → Option V)
    (t : Fin l → J) : Finset J := by
  classical
  exact (unseen π A c t).image π

theorem reject_le (π : X → J) (A : Finset X) (c : X → Option V) (t : Fin l → J) :
    (reject π A c t).card ≤ (unseen π A c t).card := by
  classical
  exact card_image_le

theorem Load.unseen_le (w : Load π A m) (c : X → Option V) (t : Fin l → J) :
    (unseen π A c t).card ≤ m * (reject π A c t).card := by
  classical
  exact w.project (fun _ h ↦ (mem_unseen.mp h).1)

variable [Fintype J]

noncomputable def passes (π : X → J) (A : Finset X) (c : X → Option V)
    (t : Fin l → J) (d : Nat) : Finset (Fin d → J) := by
  classical
  exact Fintype.piFinset (fun _ : Fin d ↦ (reject π A c t)ᶜ)

theorem mem_passes {s : Fin d → J} :
    s ∈ passes π A c t d ↔ ∀ i, ∀ x ∈ A, π x = s i →
      ∃ a v, c x = some v ∧ provides π A c (t a) v := by
  classical
  simp only [passes,Fintype.mem_piFinset,mem_compl,reject,mem_image,mem_unseen,
    not_exists,not_and,mem_sources]
  grind

theorem passes_card (π : X → J) (A : Finset X) (c : X → Option V) (t : Fin l → J)
    (d : Nat) :
    (passes π A c t d).card = (Fintype.card J - (reject π A c t).card)^d := by
  classical
  rw [passes,Fintype.card_piFinset]
  simp [Finset.card_compl]

noncomputable def success (π : X → J) (A : Finset X) (c : X → Option V) (l d : Nat) :=
  ∑ t : Fin l → J, (passes π A c t d).card

def Majority (π : X → J) (A : Finset X) (c : X → Option V) (l d : Nat) :=
  Fintype.card J^l * Fintype.card J^d < 2 * success π A c l d

end Training

end Portions

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
