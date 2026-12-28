module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShareAway

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

namespace Share

open Concentration Finset
open Attention (Law mass)
open Policies.Reach (Solo Entry Pool budget budget_poly)

open Folded
open Cuts (Full)
open CountTests (denied)

namespace Wallet

variable {W : Law m} {u : Event m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (B : Policies.Rules m q)

theorem flex_split (T : Tagged P bits m q σ r) (z k : Nat) :
    Many.flexGap hh S T (anyAt (missedBy B)) z k =
      Many.flexGap hh S T (conflict m q) z k +
      Many.flexGap hh S T (anyAt (clear (missedBy B))) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  unfold Many.flexGap
  simp only [split B z k,Lottery.Retry.mean,← add_div,← Finset.sum_add_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T j.val z) (S.S z)
    _ _ (apart (u := missedBy B) z k)

theorem raw_split (A : Phase.Private.Original P bits m σ r) (z k : Nat) :
    Many.rawGap hh S A q (anyAt (missedBy B)) z k =
      Many.rawGap hh S A q (conflict m q) z k +
      Many.rawGap hh S A q (anyAt (clear (missedBy B))) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  unfold Many.rawGap
  simp only [split B z k,Lottery.Retry.mean,← add_div,← Finset.sum_add_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A j.val z) (S.S z)
    _ _ (apart (u := missedBy B) z k)

theorem remove {x a b c : Amount} (close : Residual.Close x a)
    (eq : ∀ z k, a z k = b z k + c z k) :
    Residual.Close (fun z k ↦ x z k - b z k) c := by
  have same : (fun z k ↦ (x z k - b z k) - c z k) = fun z k ↦ x z k - a z k :=
    funext fun z ↦ funext fun k ↦ by rw [eq,sub_add_eq_sub_sub]
  unfold Residual.Close
  rw [same]
  exact close

end Wallet

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
