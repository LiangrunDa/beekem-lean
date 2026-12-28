module

public import Proofs.BeeKEM.PPT.Frontier.PoolClass
public import Proofs.BeeKEM.PPT.Frontier.PoolTotal
public import Proofs.BeeKEM.PPT.Frontier.PoolPrint

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels Phase.Private Phase.Private.Window
open Residual (magnitude)

open Select.Meter (Actor)

theorem Training.flex_bounded {σ : Nat → Type} (U : Nat → Tagged P bits m q σ r) :
    Training.Bounded (Training.flexActors U) :=
  fun z k a ↦ Actor.tagged_limit (Phase.Private.fix (U (Oracle.RandomBits.clipped q z k)) a.val) z

theorem Training.raw_bounded {σ : Nat → Type} (q : Nat → Nat)
    (B : Nat → Phase.Private.Original P bits m σ r) : Training.Bounded (Training.rawActors q B) :=
  fun z k a _ ↦ Actor.originals_limit q (Phase.Private.fix (B (Oracle.RandomBits.clipped q z k)) a.val) z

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
open scoped ENNReal
open Oracle.RandomBits (clipped)
open Phase.Private.Window.Sampler.Bucket (half half_poly)

open Training
open Levels.Family.Disclosure.Reads
open Training.Pool (Supports Share Classifier signal)

variable {U : Nat → Tagged P bits m q σ r} {B : Nat → Phase.Private.Original P bits m σ r}
    {d : Nat → Nat} {F : Pool.Signals S m q r L} {C : Classifier d}

include b hk se

theorem FlexControl.pool_close (client : FlexControl (channel S W m) W U)
    (u : Pool.Program F) (ready : Supports F true (flexActors U)) :
    Residual.Close (fun z k ↦ totalFlex (Varying.positive q) S (U (clipped q z k)) z k)
      (unfilled S true (flexActors U)) := by
  refine Pool.close (bounded p.size.members) (bounded p.size.queries) (bounded u.cardTime)
    (flex_bounded U) ready ?_
  intro e
  let N := FairRows.trialsBase e
  have time := FairRows.base_time e
  have x := client.expand p (Training.extra_time p time)
  have near := Moving.flex_gate (Training.boxes b time) hk se x (Pool.printer p u time)
    (gate_fast p.size) (Pool.explains F N)
  rw [Moving.flex_total] at near
  simp only [Extra.flex_total] at near
  exact ⟨fun z k a ↦ flexPlayer (Extra.expand (extra S m q N) (U k)) a.val z,
    fun z k ↦ Extra.flex_play (extra S m q N) (U (clipped q z k)) z,near⟩

include out

theorem RawControl.pool_close (client : RawControl (channel S W m) q B)
    (u : Pool.Program F) (ready : Supports F false (rawActors q B)) :
    Residual.Close (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S
        (B (clipped q z k)) z k)
      (unfilled S false (rawActors q B)) := by
  refine Pool.close (bounded p.size.members) (bounded p.size.queries) (bounded u.cardTime)
    (raw_bounded q B) ready ?_
  intro e
  let N := FairRows.trialsBase e
  have time := FairRows.base_time e
  have x := client.expand p (Training.extra_time p time)
  have near := Moving.raw_gate (Training.boxes b time) hk se out x (Pool.printer p u time)
    (gate_fast p.size) (Pool.explains F N)
  rw [Moving.raw_total] at near
  simp only [Extra.raw_total] at near
  exact ⟨fun z k a _ ↦ rawPlayer q (Extra.expand (extra S m q N) (B k)) a.val z,
    fun z k a v ↦ funext fun _ ↦ Extra.raw_play (extra S m q N) (B (clipped q z k)) q z a v,near⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
