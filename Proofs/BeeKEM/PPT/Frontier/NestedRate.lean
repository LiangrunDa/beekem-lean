module

public import Proofs.BeeKEM.PPT.Frontier.NestedSecurity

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

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Levels.Family.Disclosure.Reads
open Lottery.Retry (mean)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open FairRows
namespace Pieces

open EndClient (test raw flex raw_play flex_play)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

open Phase.Learning

def missed (m q d : Nat → Nat) (e : Nat) : PublicEvent m := fun z k t ↦
  Game.Accept k true t ∧ ¬ Each (q z) k e (d z) t

variable (e : Nat) (d : Nat → Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits)

theorem event_rate (z k : Nat) (f : Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Tagged (P z) (bits z) (m z) (q z))
    (lim : ∀ ids, Game.QueryBound (A ids) (q z+1)) :
    Levels.Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z) f k A (S.S z)
      (fun _ ↦ EndFilter.scored (test m q (neg (scan m q d e)) z k) k) =
    Levels.Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z) f k A (S.S z)
      (fun _ ↦ missed m q d e z k) := by
  funext b
  apply congrArg (Measure.real _)
  ext ω
  have h := joint_bound (protocol S hh m q z) f A k ω b lim
  have real : Replayed (Joint.run k (protocol S hh m q z) f A ω b) :=
    Replayed.derived _ _ _ _ _ _ _
  refine and_congr_right fun _ ↦ ?_
  exact (iff_of_eq (Bool.not_eq_true' _)).trans (Bool.eq_false_iff.trans (not_congr (scan_iff d e z k _ real h)))

theorem flex_missed (T : Tagged P bits m q σ r) (z k : Nat) (le : k ≤ q z+2) :
    totalFlex hh S (flex (neg (scan m q d e)) T k) z k =
      Many.flexGap hh S T (missed m q d e) z k := by
  have cap : clipped q z k = k := min_eq_left le
  unfold totalFlex Phase.Randomize.avg Many.flexGap
  refine congrArg mean (funext fun j ↦ ?_)
  unfold Residual.flexTotal
  dsimp only
  rw [flex_play,cap,EndFilter.flex_rate]
  exact congrArg diff (event_rate e d hh S z k _ _ (Actor.tagged_limit (fix T j.val) z))

theorem raw_missed (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat)
    (z k : Nat) (le : k ≤ q z+2) :
    totalRaw m q h hh S (raw q (neg (scan m q d e)) D k) z k =
      Many.rawGap hh S D q (missed m q d e) z k := by
  have cap : clipped q z k = k := min_eq_left le
  unfold totalRaw Phase.Randomize.avg Many.rawGap
  refine congrArg mean (funext fun j ↦ ?_)
  unfold Residual.rawTotal
  dsimp only
  rw [raw_play,cap,EndFilter.raw_rate]
  exact congrArg diff (event_rate (m := m) (q := q) e d hh S z k Data.unchanged _
    (fun _ ↦ Actor.originals_limit q (fix D j.val) z))

end Pieces

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
