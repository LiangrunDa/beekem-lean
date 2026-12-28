module

public import Proofs.BeeKEM.Security.CommonKeyedBound
public import Proofs.BeeKEM.Security.PhaseByKeyScheme
public import Proofs.BeeKEM.Security.PhaseAutoAverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.ByKey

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

noncomputable def stageError (z k : Nat) (d : Seed (bits z) (N z) (q z+1)) : ℝ :=
  Pack.Profile.error (Policy.profile (U z k d)) k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
    (fun t ↦ stage (J z) k d (A z t)) (S z)

noncomputable def averageError : Amount := fun z k ↦ mean (stageError J U hh K e S f A z k)

def RareError : Prop := UniformSmall (magnitude (averageError J U hh K e S f A))

noncomputable def stageMiss (z k : Nat) (d : Seed (bits z) (N z) (q z+1)) : ℝ :=
  Pack.Profile.missed (Policy.profile (U z k d)) k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
    (fun t ↦ stage (J z) k d (A z t)) (S z)

noncomputable def averageMiss : Amount := fun z k ↦ mean (stageMiss J U hh K e S f A z k)

def Low : Prop := UniformSmall (magnitude (averageMiss J U hh K e S f A))

noncomputable def stageScored (z k : Nat) (d : Seed (bits z) (N z) (q z+1)) : ℝ :=
  Pack.Profile.scored (Policy.profile (U z k d)) k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
    (fun t ↦ stage (J z) k d (A z t)) (S z)

noncomputable def averageScored : Amount := fun z k ↦ mean (stageScored J U hh K e S f A z k)

def RareScored : Prop := UniformSmall (magnitude (averageScored J U hh K e S f A))

end Values

variable (J : Cuts q N)
variable (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (v : Dual.Consistent K S)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
include v room independent

theorem raw_estimate (U : Original P bits m q h N B) {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (reads : Reads J (lift U) (fun z _ ↦ A z)) :
    Estimate N q h B (rawTotal m q h hh K e S A)
      (rawTerm (rawTests J U hh e fill pad A) S)
      (averageError J (lift U) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z))
      (averageMiss J (lift U) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z)) := by
  intro z k hk
  rw [rawTotal, raw_rate (J z) _ _ _ _ k (limit z)]
  let D := fun d ↦ (U z k d).original (hh z) (fill z) k (pad z) (e z)
    (stage (J z) k d (A z))
  refine merge_raw (Plain.inputs m q h S bits z) ((J z).nonempty (bits z)) D _ _ _ ?_
  intro d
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
      (flexTerm (flexTests J U hh e enc fill pad A) S)
      (averageError J U hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A)
      (averageMiss J U hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A) := by
  intro z k hk
  rw [flexTotal, flex_rate (J z) _ _ _ _ k _ _ (limit z)]
  let D := fun d ↦ Policy.exported (U z k d) (hh z) (fill z) k (pad z) (e z) (enc z)
    (fun t ↦ stage (J z) k d (A z t))
  refine merge_flex (Plain.inputs m q h S bits z) ((J z).nonempty (bits z)) D _ _ _ ?_
  intro d
  exact Policy.flex_bounds k (fill z) (pad z) (v z) (room z) (independent z) (U z k d)
    (parse z) (uniform z) (fun t ↦ stage_limit _ _ d (limit z t)) (reads z k hk d)

end Proofs.BeeKEM.Security.Live.Phase.ByKey
