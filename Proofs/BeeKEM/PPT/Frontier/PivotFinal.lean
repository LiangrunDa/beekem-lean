module

public import Proofs.BeeKEM.PPT.Frontier.PivotPair
public import Proofs.BeeKEM.PPT.Frontier.PivotTally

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

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Lottery.Retry (mean)
open Phase.Learning Phase.Learning.BatchFit.Prune

namespace Pieces

variable (e j : Nat) (S : Setup P bits)

theorem crossing_bound (z k : Nat)
    (f : Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z))
    (A : Derived.Tagged (P z) (bits z) (m z) (q z))
    (lim : ∀ ids, Game.QueryBound (A ids) (q z+1)) (d i : Nat) :
    |seenChange e j S q z k f A d i| ≤ crossing e j S q z k f A d i := by
  rw [← seen_change e j S z k f A lim, diff, diff, sub_sub_sub_comm]
  exact cross_bound e (trialsBase j) (Varying.positive q) S z k f A lim d i

theorem flex_tally (T : Tagged P bits m q σ r) (z k : Nat) :
    magnitude (increments q (flexRestored e j S T)) z k ≤ flexCross e j S T z k := by
  apply tally_bound
  intro z a d i le
  rw [flex_seen _ _ _ _ _ _ _ _ le]
  exact mean_abs_le fun t ↦ crossing_bound e j S z a _ _
    (Actor.tagged_limit (fix T t.val) z) d i

theorem raw_tally (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat) (z k : Nat) :
    magnitude (increments q (rawRestored e j S D q)) z k ≤ rawCross e j S D q z k := by
  apply tally_bound
  intro z a d i le
  rw [raw_seen _ _ _ _ _ _ _ _ _ le]
  exact mean_abs_le fun t ↦ crossing_bound (q := q) e j S z a Data.unchanged
    (fun _ ↦ rawPlayer q D t.val z) (fun _ ↦ Actor.originals_limit q (fix D t.val) z) d i

end Pieces

include b hk se ph room small

theorem FlexClient.cross_bound (client : FlexClient (channel S W m) W T) (e j : Nat) :
    FlexBound hh S T (flexCross e j S T) := by
  apply flex_bound_of_ki (bounded p.size.members) (bounded p.size.queries) ph room small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  exact (up_to_of_close (client.restore_close b hk se e j)).mono
    (fun z k _ ↦ flex_tally e j S T z k)

theorem FlexClient.secure_of_cross (client : FlexClient (channel S W m) W T) {e j : Nat}
    (rare : UniformSmall (flexCross e j S T)) : FlexSecure hh S T :=
  (client.cross_bound b hk se ph room small e j).secure rare

include out

theorem RawClient.cross_bound (client : RawClient (channel S W m) q D) (e j : Nat) :
    RawBound hh S D q (rawCross e j S D q) := by
  apply raw_bound_of_ki (bounded p.size.members) (bounded p.size.queries) ph room small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  exact (up_to_of_close (client.restore_close b hk se out e j)).mono
    (fun z k _ ↦ raw_tally e j S D q z k)

theorem RawClient.secure_of_cross (client : RawClient (channel S W m) q D) {e j : Nat}
    (rare : UniformSmall (rawCross e j S D q)) : RawSecure hh S D q :=
  (client.cross_bound b hk se out ph room small e j).secure rare

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
