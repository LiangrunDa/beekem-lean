module

public import Proofs.BeeKEM.PPT.Frontier.TallyClient

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Tally

open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window Copies

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {T : Phase.Private.Tagged P bits m q σ r}

def independent (S : Setup P bits) (q : Nat → Nat) (T : Phase.Private.Tagged P bits m q σ r) :
    Phase.Private.Tagged P bits m q σ (Extra.width r (Training.width S m q)) :=
  fun z a ↦
    let i := Extra.unpack r (Training.width S m q) z a.val
    let s := Training.side S m q z i.2
    let c := Extra.expand (Training.width S m q) T z a
    {c with value := fun ids ↦
      let d := c.value ids
      {d with value := actor (bank (Varying.positive q z) s.1.1.1) d.value}}

theorem independent_join (S : Setup P bits) (q : Nat → Nat)
    (T : Phase.Private.Tagged P bits m q σ r) (z : Nat) (t : Fin (Phase.Private.count r z))
    (j : Fin (2 ^ Training.width S m q z)) (ids : Wide.Slot (q z) → (P z).PK) :
    ((independent S q T z (Extra.join r (Training.width S m q) z (t,j))).value ids).value =
      actor (bank (Varying.positive q z) (Training.side S m q z j).1.1.1)
        ((T z t).value ids).value := by
  simp only [independent, Extra.expand, Extra.unpack_join]

theorem independent_client (p : Inputs S W m q r) (client : FlexClient (channel S W m) W T) :
    FlexClient (channel S W m) W (independent S q T) := by
  obtain ⟨driver,bound,time,poly,run⟩ := realizes p client (independentData_time p)
  refine ⟨driver,bound,time,poly,?_⟩
  intro z x ids
  obtain ⟨⟨t,j⟩,rfl⟩ := (Extra.join r (Training.width S m q) z).surjective x
  rw [independent_join]
  exact run z t _ _ (independentData_value p z t j) ids

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Tally
