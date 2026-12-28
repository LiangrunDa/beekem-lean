module

public import Proofs.BeeKEM.PPT.Frontier.LearnTotal
public import Proofs.BeeKEM.PPT.Frontier.LearnPrint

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

open Training
open Levels.Family.Disclosure.Reads

variable {U : Nat → Tagged P bits m q σ r} {B : Nat → Phase.Private.Original P bits m σ r}
    {N : Nat → Nat}

include b hk se

theorem FlexControl.sample_close (client : FlexControl (channel S W m) W U)
    (time : ComputableInPolyTime N encUnary encUnary) :
    Residual.Close (fun z k ↦ totalFlex (Varying.positive q) S (U (clipped q z k)) z k)
      (residual S true (flexActors U) N) := by
  obtain ⟨u⟩ := flex_train b client
  have x := client.expand p (Training.extra_time p time)
  have near := Moving.flex_gate (Training.boxes b time) hk se x (printer p u time)
    (gate_fast p.size) (explains S true (flexActors U) N)
  rw [Moving.flex_total] at near
  simp only [Extra.flex_total] at near
  rw [← Training.residual_eq S true (flexActors U) N
    (fun z k a ↦ flexPlayer (Extra.expand (extra S m q N) (U k)) a.val z)
    (fun z k ↦ Extra.flex_play (extra S m q N) (U (clipped q z k)) z)]
  exact near

theorem FlexControl.invalid_close (client : FlexControl (channel S W m) W U)
    (pack : Packed S true (flexActors U)) :
    Residual.Close (fun z k ↦ totalFlex (Varying.positive q) S (U (clipped q z k)) z k)
      (fun z k ↦ Many.flexGap (Varying.positive q) S (U (clipped q z k))
        (invalid m q) z (clipped q z k)) := by
  have lim : Training.Bounded (flexActors U) :=
    fun z k a ↦ Actor.tagged_limit (Phase.Private.fix (U (clipped q z k)) a.val) z
  have close := Training.train_close (bounded p.size.queries) lim pack
    (fun e ↦ client.sample_close b hk se (FairRows.base_time e))
  have eq : unfilled S true (flexActors U) = (fun z k ↦ Many.flexGap (Varying.positive q) S
      (U (clipped q z k))
      (invalid m q) z (clipped q z k)) := by
    funext z k
    simp only [Training.unfilled,flexActors,EndClient.clip_twice]
    rfl
  rw [← eq]
  exact close

include out

theorem RawControl.sample_close (client : RawControl (channel S W m) q B)
    (time : ComputableInPolyTime N encUnary encUnary) :
    Residual.Close (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S
        (B (clipped q z k)) z k)
      (residual S false (rawActors q B) N) := by
  obtain ⟨u⟩ := raw_train b client
  have x := client.expand p (Training.extra_time p time)
  have near := Moving.raw_gate (Training.boxes b time) hk se out x (printer p u time)
    (gate_fast p.size) (explains S false (rawActors q B) N)
  rw [Moving.raw_total] at near
  simp only [Extra.raw_total] at near
  rw [← Training.residual_eq S false (rawActors q B) N
    (fun z k a _ ↦ rawPlayer q (Extra.expand (extra S m q N) (B k)) a.val z)
    (fun z k a v ↦ funext fun _ ↦ Extra.raw_play (extra S m q N)
      (B (clipped q z k)) q z a v)]
  exact near

theorem RawControl.invalid_close (client : RawControl (channel S W m) q B)
    (pack : Packed S false (rawActors q B)) :
    Residual.Close (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S
        (B (clipped q z k)) z k)
      (fun z k ↦ Many.rawGap (Varying.positive q) S (B (clipped q z k)) q
        (invalid m q) z (clipped q z k)) := by
  have lim : Training.Bounded (rawActors q B) :=
    fun z k a _ ↦ Actor.originals_limit q (Phase.Private.fix (B (clipped q z k)) a.val) z
  have close := Training.train_close (bounded p.size.queries) lim pack
    (fun e ↦ client.sample_close b hk se out (FairRows.base_time e))
  have eq : unfilled S false (rawActors q B) = (fun z k ↦ Many.rawGap (Varying.positive q) S
      (B (clipped q z k)) q
      (invalid m q) z (clipped q z k)) := by
    funext z k
    unfold Training.unfilled rawActors
    simp only [EndClient.clip_twice]
    rfl
  rw [← eq]
  exact close

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
