module

public import Proofs.BeeKEM.Security.VisibleRouteExtend

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Coherent

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Agreement
open Phase.Private
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T B : Tagged P bits m q σ r} {A C : Phase.Private.Original P bits m σ r}

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

def TaggedExtension (T B : Tagged P bits m q σ r) : Prop :=
  ∀ z i ids, Extension (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    ((T z i).value ids).value ((B z i).value ids).value

def OriginalExtension (q : Nat → Nat) (A C : Phase.Private.Original P bits m σ r) : Prop :=
  ∀ z i, Extension (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    (A z i).value (C z i).value

theorem tagged (ready : FlexFast T) :
    ∃ B : Tagged P bits m q σ r, FlexFast B ∧ TaggedExtension hh S T B := by
  choose g ext using fun z i ids ↦
    extend (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
      ((T z i).value ids).value (fun _ _ ↦ rfl)
  let B : Tagged P bits m q σ r := fun z i ↦
    ⟨fun ids ↦ ⟨g z i ids,((T z i).value ids).steps⟩,(T z i).steps⟩
  obtain ⟨⟨p,pp,init⟩,u,pu,price⟩ := ready
  exact ⟨B,⟨⟨p,pp,init⟩,u,pu,fun z i ids ↦
    ⟨(price z i ids).1,(ext z i ids).within (price z i ids).2⟩⟩,ext⟩

theorem original (ready : RawFast q A) :
    ∃ C : Phase.Private.Original P bits m σ r, RawFast q C ∧ OriginalExtension hh S q A C := by
  choose g ext using fun z i ↦
    extend (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
      (A z i).value (fun _ _ ↦ rfl)
  let C : Phase.Private.Original P bits m σ r := fun z i ↦ ⟨g z i,(A z i).steps⟩
  obtain ⟨⟨p,pp,init⟩,u,pu,price⟩ := ready
  exact ⟨C,⟨⟨p,pp,init⟩,u,pu,fun z i ↦ (ext z i).within (price z i)⟩,ext⟩

variable {hh S}

theorem TaggedExtension.only (ext : TaggedExtension hh S T B) (z i : Nat)
    (ids : Slot (q z) → (P z).PK) : Redact.PublicOnly ((fix B i z) ids).value (q z+1) :=
  (ext z _ ids).only _

theorem OriginalExtension.only (ext : OriginalExtension hh S q A C) (z i : Nat) :
    Redact.PublicOnly (fix C i z) (q z+1) := (ext z _).only _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Coherent
