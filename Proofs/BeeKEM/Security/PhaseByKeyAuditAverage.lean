module

public import Proofs.BeeKEM.Security.PhaseByKeyAudit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.ByKey.Audit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h N B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Pack.Keyed (Policy)
open Auto (Estimate rawTerm flexTerm)
open Residual (Amount rawTotal flexTotal magnitude)

section Values

variable (J : Cuts q N) (U : Tagged P bits m q h N B)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (C : Audit bits q N)

noncomputable def loss (z k : Nat) (d : Seed (bits z) (N z) (q z+1)) : ℝ :=
  if C z k d then stageMiss J U hh K e S f A z k d else stageError J U hh K e S f A z k d

noncomputable def averageLoss : Amount := fun z k ↦ mean (loss J U hh K e S f A C z k)

def Low : Prop := UniformSmall (magnitude (averageLoss J U hh K e S f A C))

end Values

variable (J : Cuts q N) (C : Audit bits q N)
variable (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (v : Dual.Consistent K S)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
include v room independent

theorem raw_estimate (U : Original P bits m q h N B) {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (reads : Reads J (lift U) (fun z _ ↦ A z)) :
    Estimate N q h B (rawTotal m q h hh K e S A)
      (rawTerm (rawTests J C U hh e fill pad A) S)
      (averageError J (lift U) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z))
      (averageLoss J (lift U) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) C) := by
  intro z k hk
  rw [rawTotal, raw_rate (J z) _ _ _ _ k (limit z)]
  let D := fun d ↦ (U z k d).original (hh z) (fill z) k (pad z) (e z)
    (stage (J z) k d (A z))
  refine merge_raw (Plain.inputs m q h S bits z) ((J z).nonempty (bits z)) (fun d ↦ filtered (C z k d) (D d)) _ _ _ ?_
  intro d
  apply raw_filter
  obtain ⟨key⟩ := nonempty_of_isProbabilityMeasure (S z).pairs
  exact (U z k d).raw_bounds k (fill z) (pad z) (v z) (room z) (independent z)
    (stage_limit _ _ d (limit z)) (reads z k hk d (fun _ ↦ key.1))

theorem flex_estimate (U : Tagged P bits m q h N B) {A : Derived.Actors P bits m q}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (uniform : ∀ z, MeasurePreserving (enc z) (S z).keys (IdealSecret.uniform (bits z)))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (reads : Reads J U A) :
    Estimate N q h B (flexTotal hh K e S A enc decode)
      (flexTerm (flexTests J C U hh e enc fill pad A) S)
      (averageError J U hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A)
      (averageLoss J U hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A C) := by
  intro z k hk
  rw [flexTotal, flex_rate (J z) _ _ _ _ k _ _ (limit z)]
  let D := fun d ↦ Policy.exported (U z k d) (hh z) (fill z) k (pad z) (e z) (enc z)
    (fun t ↦ stage (J z) k d (A z t))
  refine merge_flex (Plain.inputs m q h S bits z) ((J z).nonempty (bits z)) (fun d ↦ filtered (C z k d) (D d)) _ _ _ ?_
  intro d
  apply flex_filter
  exact Policy.flex_bounds k (fill z) (pad z) (v z) (room z) (independent z) (U z k d)
    (parse z) (uniform z) (fun t ↦ stage_limit _ _ d (limit z t)) (reads z k hk d)

end Proofs.BeeKEM.Security.Live.Phase.ByKey.Audit
