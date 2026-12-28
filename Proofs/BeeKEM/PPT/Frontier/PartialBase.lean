module

public import Proofs.BeeKEM.PPT.Frontier.NestedFinal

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

open Pieces
open Inspect (skipMirror skipMirror_fast)

variable {d : Nat → Nat} {e : Nat} (pos : ∀ z, 0 < d z)
    (time : ComputableInPolyTime d encUnary encUnary)
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Tagged P bits m q σ r}

open Levels.Family.Disclosure
open Oracle.RandomBits (clipped_le clipped_pos)

include b hk se

theorem FlexControl.silent (client : FlexControl (channel S W m) W U)
    (never : ∀ a j z ids, Wide.NeverCompromise (flexPlayer (U a) j z ids)) :
    UniformSmall (magnitude (fun z k ↦ totalFlex (Varying.positive q) S (U (clipped q z k)) z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨u,host⟩ := Host.flexible p b
  have run := client.protocol channel_standard host ((Inspect.single m q r).flexAudit p false)
  have time := ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) (1 : Nat)
  have gaps := (run.work b time).gaps hk se
  have pm := bounded p.size.members
  have pq := bounded p.size.queries
  have bound := Common.scale pq (Varying.poly_height pq) (PolyBound.const 1)
    (audit_flex_small pm pq (singleRow m q) U false gaps)
    ((singleRow m q).flex_account (Varying.positive q) S U (fun _ ↦ Nat.lt_succ_self _))
  apply bound.iff_small.mpr
  rw [singleRow_residual _ _ _ _ _ never]
  exact PPT.uniform_of_zero (fun _ _ _ ↦ rfl)

include out

theorem RawControl.silent (client : RawControl (channel S W m) q B)
    (never : ∀ a j z ids, Wide.NeverCompromise ((fun (_ : Wide.Slot (q z) → (P z).PK) ↦ rawPlayer q (B a) j z) ids)) :
    UniformSmall (magnitude (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S (B (clipped q z k)) z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨u,host⟩ := Host.raw p b
  have run := client.protocol channel_standard host ((Inspect.single m q r).rawAudit p false)
  have time := ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) (1 : Nat)
  have gaps := (run.work b time).gaps hk se out
  have pm := bounded p.size.members
  have pq := bounded p.size.queries
  have bound := Common.scale pq (Varying.poly_height pq) (PolyBound.const 1)
    (audit_raw_small pm pq (singleRow m q) B false gaps)
    ((singleRow m q).raw_account (Varying.positive q) S B (fun _ ↦ Nat.lt_succ_self _))
  apply bound.iff_small.mpr
  rw [singleRow_residual _ _ _ _ _ never]
  exact PPT.uniform_of_zero (fun _ _ _ ↦ rfl)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
