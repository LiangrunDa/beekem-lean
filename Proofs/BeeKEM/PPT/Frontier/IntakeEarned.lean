module

public import Proofs.BeeKEM.PPT.Frontier.IntakeTotal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Trials)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Listing)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window
open Phase.Private (fix flexPlayer)
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Lottery.Retry (mean)
open Select.Meter (Actor)
open Residual (magnitude)
open Layers (loss flexGain)
open Levels.Family (cut scale_small)
open Moving (size)

section

variable {P : Suite} {n m q h L : Nat} {I : Type}
    (f : Selector P m q I) (G : I → Listing m q L)
    (hh : 0 < h) (fill : P.SK) (k : Nat) (pad : Bits n) (i : Wide.Slot q)
    (A : Derived.Tagged P n m q) (enc : P.DK → Bits n)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit)
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

private theorem balance [DecidableEq I] [Fintype I] (K : Keys P) (e : P.SK ↪ Bits n)
    (v : Two.Consistent S K) (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (room : Nat.clog 2 (q+2) < h) (pos : ∀ d, (G d).Positive) (unique : ∀ d, (G d).Unique)
    (decode : Bits n → P.SK) (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ ids, Game.QueryBound (A ids) (q+1)) :
    diff (axis f hh k i A S G K e (Derived.transform enc decode)) =
      ∑ d, ((G d).expand h).flexSum hh fill k pad i S (restrict f d A) enc := by
  rw [diff, axis_sum _ _ _ _ _ _ _ _ _ _ pos unique, axis_sum _ _ _ _ _ _ _ _ _ _ pos unique,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  exact (G d).flex_axis hh k K e fill pad S v independent room (pos d) i (restrict f d A)
    enc decode parse uniformKey (restrict_bound f d A limit)

end

variable {P : Nat → Suite} {bits m q r s L : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {Y : Signal P m q r s}
    {G : Moving.Plans m q L (Extra.width r s)}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
local notation "N" => size L H

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

private theorem branch_average (Y : Signal P m q r s) (G : Moving.Plans m q L (Extra.width r s))
    (S : Setup P bits) (U : Nat → Phase.Private.Tagged P bits m q σ r) (z k l : Nat) :
    (mean fun a : Fin (Phase.Private.count r z) ↦
      ∑ i, ((Notice.branch G z k a i (label s l z)).expand (H z)).flexSum (pos z)
        (S.fill z) k (S.pad z) i (S.S z)
        (restrict (Y z k a i) (label s l z) (flexPlayer (U (clipped q z k)) a.val z)) (S.enc z)) =
      (loss (q z) (N z) (H z) : ℝ) * flexGain S (family Y G S U l) z k := by
  let D := family Y G S U l z k
  let w := Plain.supply (S.S z) (bits z) (m z) (q z) (H z)
  let μ := Flex.tapes w (bits z) (H z) (Wide.count (m z) (q z) (H z))
  let f := fun (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (v : Fin (N z))
      (j : Wide.Slot (q z)) (b : Bool) ↦
    let J := (Notice.branch G z k a i (label s l z)).expand (H z)
    Adaptive.flexGap (J.policy v) (J.depth v) (J.test v) (pos z) (S.fill z) k (S.pad z)
      i j b (restrict (Y z k a i) (label s l z) (flexPlayer (U (clipped q z k)) a.val z))
      (S.enc z) (S.S z)
  exact Layers.average (Phase.Private.positive r z) f _
    (Trials.pair D.keys (Batch.hkr μ) D.cipher (Batch.cpa μ))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem earned_small (p : Inputs S W m q r) (pl : PolyBound L) (sound : Moving.Sound G)
    (ok : UniformSmall (magnitude (cut q (total s S (family Y G S U))))) :
    UniformSmall (magnitude (cut q (earned S Y G U))) := by
  refine scale_small (Moving.factor_poly (bounded p.size.queries) pl) ok ?_
  intro z k hp
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  let j := clipped q z k
  dsimp only [cut, earned, total]
  rw [Finset.mul_sum]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun d _ ↦ branch_average Y G S U z j d.val)
  simp only [label_val]
  rw [← Phase.Learning.mean_sum]
  apply congrArg mean
  funext a
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have yes := sound z j (clipped_pos q z hp) (clipped_le q z k)
  exact balance (Y z j a i) (Notice.branch G z j a i) (pos z) (S.fill z) j (S.pad z) i
    (flexPlayer (U (clipped q z j)) a.val z) (S.enc z) (S.S z) (S.K z) (S.e z)
    (S.consistent z) (S.independent z) (Nat.lt_succ_self _)
    (fun d ↦ sound.positive z j (clipped_pos q z hp) (clipped_le q z k)
      (Extra.join r s z (a,d)) i)
    (fun d ↦ (yes (Extra.join r s z (a,d)) i).2)
    (S.decode z) (S.parse z) (S.uniformKey z)
    (Actor.tagged_limit (fix (U (clipped q z j)) a.val) z)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
