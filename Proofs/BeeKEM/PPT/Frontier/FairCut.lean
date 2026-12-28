module

public import Proofs.BeeKEM.PPT.Frontier.FairProfile

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels Phase.Private Phase.Private.Window
open Residual (magnitude)

variable {p : Inputs S W m q r} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {L w h : Nat → Nat} {H : Book m q L w} {hh : ∀ z, 0 < h z}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError)

open Levels.Family
open Select.Meter (Actor)
open scoped ENNReal
open Oracle.RandomBits (clipped)
open Phase.Private.Window.Sampler.Bucket (half half_poly)

open FairRows
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

namespace FairRows

abbrev trialsBase (e : Nat) : Nat → Nat := fun z ↦ (z+1)^e

theorem base_pos (e : Nat) (z : Nat) : 0 < trialsBase e z := Nat.pow_pos (Nat.succ_pos _)

theorem base_time (e : Nat) :
    ComputableInPolyTime (trialsBase e) encUnary encUnary :=
  (unary_pow e).comp (unary_add' id' (.const 1))

def Matching (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)) (r : Nat → Nat)
    (X : Nat → Derived.Actors P bits m q) : Prop :=
  ∀ i, ∃ e : Nat, Sampler.Profile.Matching (sampler m q r) (trialsBase e) hh S f X i

end FairRows

noncomputable def rawOutside (S : Setup P bits) (D : Phase.Private.Original P bits m σ r)
    (q : Nat → Nat) :=
  Sampler.Profile.outside (q := q) (Varying.positive q) S
    (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q D j z) r

noncomputable def flexOutside (S : Setup P bits) (T : Tagged P bits m q σ r) :=
  Sampler.Profile.outside (Varying.positive q) S
    (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T) r

include b hk se

theorem FlexClient.outside_close (client : FlexClient (channel S W m) W T)
    (matching : Matching (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)) :
    Residual.Close (totalFlex (Varying.positive q) S T) (flexOutside S T) := by
  apply UpTo.all
  intro i
  obtain ⟨e,ok⟩ := matching i
  have same := client.profile b hk se (base_pos e) (base_time e)
  exact ⟨_,(Sampler.Profile.matching_iff _ _ _ _ _ _ (base_pos e) i).mp ok,
    Sampler.Profile.reduce _ _ _ _ _ _ (base_pos e) same⟩

include out

theorem RawClient.outside_close (client : RawClient (channel S W m) q D)
    (matching : Matching (q := q) (Varying.positive q) S
      (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q D j z)) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D)
      (rawOutside S D q) := by
  apply UpTo.all
  intro i
  obtain ⟨e,ok⟩ := matching i
  have same := client.profile b hk se out (base_pos e) (base_time e)
  exact ⟨_,(Sampler.Profile.matching_iff _ _ _ _ _ _ (base_pos e) i).mp ok,
    Sampler.Profile.reduce _ _ _ _ _ _ (base_pos e) same⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
