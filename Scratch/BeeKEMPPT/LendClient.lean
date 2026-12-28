module

public import Proofs.BeeKEM.PPT.Frontier.GroupedFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend

open Cslib Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private (flexPlayer count)
open Select.Meter (Actor)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {T : Phase.Private.Tagged P bits m q σ r}

theorem realizes (p : Inputs S W m q r) (client : FlexClient (channel S W m) W T)
    {f : Nat × Word → Word × Word} (fast : Copies.Client.Fast f) :
    ∃ (a : Driver) (bound : Nat → Nat), a.Time ∧ PolynomiallyBounded bound ∧
      ∀ z (t : Fin (count r z)) (u : Copies.Bank (P z) (m z) (q z)) (w : Word)
        (ids : Wide.Slot (q z) → (P z).PK),
        f (z,w) = (toss t, Copies.encode S z u) → ∃ e,
          Acts a (Copies.actor u ((T z t).value ids).value) ((channel S W m).request z)
            ((channel S W m).initial z w (publicCode W z ids)) ((channel S W m).response z)
            e (q z+1) bound := by
  obtain ⟨a,b,time,poly,run⟩ := Tally.realizes p client fast
  exact ⟨a,b,time,poly,fun z t u w ids eq ↦ run z t u w eq ids⟩

theorem program (p : Inputs S W m q r) (client : FlexClient (channel S W m) W T)
    {f : Nat × Word → Word × Word} (fast : Copies.Client.Fast f) :
    ∃ a : Machine.Program, ∀ (R : Nat → Nat) z (t : Fin (count r z))
      (u : Copies.Bank (P z) (m z) (q z)) (w : Fin (count R z)),
      f (z,toss w) = (toss t,Copies.encode S z u) →
        flexPlayer (Machine.tagged a (channel S W m) W q R) w.val z =
          fun ids ↦ Copies.player u (flexPlayer T t.val z ids) := by
  obtain ⟨driver,bound,time,poly,run⟩ := realizes p client fast
  obtain ⟨c,d,le⟩ := polynomiallyBounded_iff_le.mp poly
  let a : Machine.Program := ⟨driver,time,c,d⟩
  refine ⟨a,?_⟩
  intro R z t u w eq
  funext ids
  obtain ⟨e,live⟩ := run z t u (toss w) ids eq
  simp only [flexPlayer, Actor.tagged, Phase.Private.fix_eq, Actor.select]
  exact (Machine.represents (a := a) live le).trans
    (Copies.realize u ((T z t).value ids).value (q z+1))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend
