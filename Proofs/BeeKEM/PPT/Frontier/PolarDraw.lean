module

public import Proofs.BeeKEM.PPT.Frontier.PolarIndex
public import Proofs.BeeKEM.PPT.Frontier.PolarGains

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

namespace Polar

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

variable {I J : Flags r}

namespace Tuples

open Finset

def inputs (p : Inputs S W m q r) (d : Nat) : Inputs S W m q (Extra.width r (size q d)) :=
  ⟨{p.size with privateBits := unary_add' p.size.privateBits (size_time p d)},p.program,p.good,p.coin⟩

def boxes (b : Boxes p) (d : Nat) : Boxes (inputs p d) := ⟨b.encrypt,b.time,b.ok⟩

noncomputable def tally (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (z k : Nat)
    (a : Fin (count r z)) (B : Finset Nat) : Finset Nat → ℝ :=
  ballot S T z k a (high m q z k B)

noncomputable def deal (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (d : Nat)
    (B : Finset (Fin d)) : Amount :=
  fun z k ↦ mean fun a ↦ row q d z (tally S T z k a) B

theorem expanded (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (s : Nat → Nat) (z k : Nat) (a : Fin (count r z)) (v : Fin (count s z)) :
    tally S (Extra.expand s T) z k (Extra.join r s z (a,v)) = tally S T z k a := by
  funext I J
  unfold tally ballot
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg diff
  funext b
  apply congrArg mean
  funext j
  have eq : trace S (Extra.expand s T) z k (Extra.join r s z (a,v)) i b j J =
      trace S T z k a i b j J := by simp only [trace,Census.starts,Extra.flex_play]
  dsimp only
  rw [eq]

theorem deal_eq (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (d : Nat)
    (B : Finset (Fin d)) :
    deal S T d B =
    value S (Extra.expand (size q d) T) (chosen q r d univ) (chosen q r d B) := by
  funext z k
  unfold value
  rw [Extra.split]
  refine congrArg mean (funext fun a ↦ congrArg mean (funext fun v ↦ ?_))
  dsimp only [chosen]
  rw [Extra.unpack_join]
  exact (congrFun (congrFun (expanded S T (size q d) z k a v) _) _).symm
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem deal_small (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (d : Nat) (B : Finset (Fin d)) :
    UniformSmall (magnitude (Levels.Family.cut q (deal S T d B))) := by
  rw [deal_eq]
  exact safe (boxes b d) hk se (client.expand p (size_time p d))
    (chosen_fast p d univ) (chosen_fast p d B) d (fun _ _ ↦ subset_choice _ _ _ B)
    (fun _ _ ↦ small_choice _ _ _ univ)

end Tuples

end Polar

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
