module

public import Proofs.BeeKEM.PPT.Frontier.OmissionGrant
public import Proofs.BeeKEM.PPT.Frontier.OmissionChoices

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Omission

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Training (Draws side)
open Lottery.AddressSampler (rank)

open Phase.Private (count)
open Classical

open Notice (transform)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Residual (magnitude Amount)
open Lottery.Retry (mean mean_diff)
open Training (flexActors)
open scoped ENNReal

open Census (Board Voters Line scene starts)
open Finset
open Polar (delta high rest)

open Polar (Flags Fast sent)
open Levels.Family (cut)
open Moving (available)

open Polar.Tuples (size row size_time boxes inputs chosen)
open Polar (ballot)

noncomputable def deal (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (e d : Nat) (B : Finset (Fin d)) : Amount :=
  fun z k ↦ mean fun a ↦ row q d z (tally S T e z k a) B

theorem expanded (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (s : Nat → Nat) (e z k : Nat) (a : Fin (count r z)) (v : Fin (count s z)) :
    tally S (Extra.expand s T) e z k (Extra.join r s z (a,v)) = tally S T e z k a := by
  funext D V
  dsimp only [tally,ballot]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg diff
  funext b
  apply congrArg mean
  funext j
  have eq : Polar.trace S (Extra.expand s T) z k (Extra.join r s z (a,v)) i b j
      (range (q z+1) \ D) = Polar.trace S T z k a i b j (range (q z+1) \ D) := by
    simp only [Polar.trace,Census.starts,Extra.flex_play]
  rw [eq]

theorem deal_eq (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (e d : Nat)
    (B : Finset (Fin d)) :
    deal S T e d B =
    value S (Extra.expand (size q d) T) e (keep q r d B) (keep q r d univ) := by
  funext z k
  unfold value
  rw [Extra.split]
  refine congrArg mean (funext fun a ↦ congrArg mean (funext fun v ↦ ?_))
  dsimp only [keep,chosen]
  rw [Extra.unpack_join]
  exact (congrFun (congrFun (expanded S T (size q d) e z k a v) _) _).symm

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem deal_small (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (e d : Nat) (B : Finset (Fin d)) :
    UniformSmall (magnitude (cut q (deal S T e d B))) := by
  rw [deal_eq]
  exact safe (boxes b d) hk se (client.expand p (size_time p d))
    (keep_fast p d B) (keep_fast p d univ) e (keep_sub q r d B)

end Omission

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
