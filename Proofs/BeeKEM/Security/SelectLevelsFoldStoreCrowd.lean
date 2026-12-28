module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStoreWidth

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

variable (pm : PolyBound m) (pq : PolyBound q) (R : Nat)

noncomputable def names : Library m q where
  size z := Storage.width (m z) (q z) R
  poly := Storage.width_poly pm pq R
  entry z := Storage.notes (m z) (q z) R

def crowded (R : Nat) (d : Target.Selectors m q) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧ R < (Storage.payers k (d z).2.2.1 t).card

def ActualEq (p r : PublicEvent m) : Prop :=
  ∀ z k t, Timing.Actual t.dag t.log → (p z k t ↔ r z k t)

theorem names_missed (d : Target.Selectors m q) : ActualEq ((names pm pq R).missed d) (crowded R d) := by
  intro z k t log
  apply and_congr_right
  intro hit
  exact (not_congr (Storage.served (R := R) (i := (d z).2.2.1) log hit)).trans not_le

theorem actual_rate {U : Suite} {l u N v : Nat} (hl : 0 < l)
    [MeasurableSpace U.PK] [MeasurableSpace U.SK] [MeasurableSpace U.DK] [MeasurableSpace U.Coins]
    (K : Keys U) (e : U.SK ↪ Bits N) (f : Transform (Draw U u v l) N) (k : Nat)
    (B : Derived.Tagged U N u v) (D : Sources U Unit)
    {p r : Transcript (User u) → Prop} (same : ∀ t, Timing.Actual t.dag t.log → (p t ↔ r t)) :
    Groups.originalRate hl K e f k B D (fun _ ↦ p) = Groups.originalRate hl K e f k B D (fun _ ↦ r) := by
  funext bit
  apply congrArg (law (draws D u v l) (uniform N)).real
  apply Set.ext
  intro ω
  exact same _ (Timing.actual_derived (generate u v l hl K e) k ω (fun _ ↦ bit) (B (Derived.tags ω.1)) f)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {S : Setup P bits} {hh : ∀ z, 0 < h z} {p r' : PublicEvent m}

theorem ActualEq.flex (same : ActualEq p r') (T : FlexCase P bits m q) :
    flexEvent hh S T p = flexEvent hh S T r' := by
  funext z k
  exact congrArg diff (actual_rate (v := q z) (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    k (flexPlayer T.player 0 z) (S.S z) (same z k))

theorem ActualEq.raw (same : ActualEq p r') (A : RawCase P bits m q) :
    rawEvent hh S A p = rawEvent hh S A r' := by
  funext z k
  exact congrArg diff (actual_rate (v := q z) (hh z) (S.K z) (S.e z) Data.unchanged
    k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (same z k))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
