module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMatchSplit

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

namespace Matching

def fee (m q : Nat → Nat) (z : Nat) := (count m q z + 1) * loss m (expanded m q) z

def charge (m q : Nat → Nat) (z : Nat) := Target.factor m q z * fee m q z

theorem fee_poly (pm : PolyBound m) (pq : PolyBound q) (pc : PolyBound (count m q)) :
    PolyBound (fee m q) :=
  (pc.add (PolyBound.const 1)).mul (loss_poly pm (Forecast.poly pm pq))

theorem charge_poly (pm : PolyBound m) (pq : PolyBound q) (pc : PolyBound (count m q)) :
    PolyBound (charge m q) :=
  (Target.factor_poly pm pq).mul (fee_poly pm pq pc)

theorem empty_rate {U : Suite} {l u N v : Nat} (hl : 0 < l)
    [MeasurableSpace U.PK] [MeasurableSpace U.SK] [MeasurableSpace U.DK] [MeasurableSpace U.Coins]
    (K : Keys U) (e : U.SK ↪ Bits N) (f : Transform (Draw U u v l) N) (k : Nat)
    (B : Derived.Tagged U N u v) (D : Sources U Unit) :
    diff (Groups.originalRate hl K e f k B D (fun _ _ ↦ False)) = 0 := by
  have le := Replay.diff_le_mass hl K e f k B D (fun _ ↦ False)
  rw [Replay.event_zero _ _ _ _ _ _ _ _ (fun _ _ ↦ id)] at le
  exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm le bot_le)) (abs_nonneg _))

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} (pc : PolyBound (count m q))

theorem flex_empty (T : FlexCase P bits m q) (z k : Nat) :
    flexEvent hh S T ((directory pc).missed T.d) z k = 0 := by
  rw [(total pc T.d).flex T]
  exact empty_rate (v := q z) (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    k (flexPlayer T.player 0 z) (S.S z)

theorem raw_empty (A : RawCase P bits m q) (z k : Nat) :
    rawEvent hh S A ((directory pc).missed A.d) z k = 0 := by
  rw [(total pc A.d).raw A]
  exact empty_rate (v := q z) (hh z) (S.K z) (S.e z) Data.unchanged
    k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)

end Matching

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
