module

public import Proofs.BeeKEM.PPT.Frontier.MachineTime

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Phase.Private Phase.Private.Window

namespace Machine

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {M n i z : Nat} {A : Type} {enc : A ↪ Word}

open IdealSecret (Bits)
open Lottery.AddressSampler (rank)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {h : Nat → Nat} {τ : Nat → Type}
    {D : Phase.Private.Original P bits m σ r} {D' : Phase.Private.Original P bits m τ r}
    {T : Tagged P bits m q σ r} {T' : Tagged P bits m q τ r}

theorem raw_congr (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (same : ∀ i z, rawPlayer q D i z = rawPlayer q D' i z) :
    RawSecure hh S D q ↔ RawSecure hh S D' q := by
  have play (z : Nat) (u : Bits (r z)) :
      (Phase.Private.read D z u).value.player (q z+1) =
        (Phase.Private.read D' z u).value.player (q z+1) := by
    rw [read_value,read_value]
    exact same ((rank _) u).val z
  unfold RawSecure rawKI rawExcess
  simp only [RawReliable,rawBad,rawActor,Phase.Private.actor,play]

theorem flex_congr (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (same : ∀ i z, flexPlayer T i z = flexPlayer T' i z) :
    FlexSecure hh S T ↔ FlexSecure hh S T' := by
  have play (z : Nat) (u : Bits (r z)) :
      Actor.select (Phase.Private.read T z u).value =
        Actor.select (Phase.Private.read T' z u).value := by
    rw [read_value,read_value]
    exact same ((rank _) u).val z
  unfold FlexSecure flexKI flexExcess
  simp only [FlexReliable,flexBad,flexActor,Phase.Private.actor,play]

end Machine

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
