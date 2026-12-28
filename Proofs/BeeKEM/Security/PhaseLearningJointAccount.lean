module

public import Proofs.BeeKEM.Security.PhaseLearningJointIdentity
public import Proofs.BeeKEM.Security.PhaseLearningJointAverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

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
variable {m q h N w p t B W : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open ByKey (Audit)
open Residual (Amount magnitude)
open Lottery.AddressSampler (finite)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
open ByKey (averageMiss Reads)
open Pack.Keyed (Policy)
open Phase.Auto (rawTerm flexTerm)
open Residual (rawTotal flexTotal)

section Values

variable (J : Cuts q N) (U : ByKey.Tagged P bits m q h N B)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

noncomputable def stageBalance (z k : Nat) (d : Seed (bits z) (N z) (q z+1)) : ℝ :=
  balance k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
    (fun t ↦ stage (J z) k d (A z t)) (S z) (Policy.profile (U z k d))

noncomputable def averageBalance : Amount := fun z k ↦ mean (stageBalance J U hh K e S f A z k)

end Values

variable (J : Cuts q N)
variable (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (v : Dual.Consistent K S)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
include v room independent

theorem raw_account (U : ByKey.Original P bits m q h N B) {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (reads : Reads J (ByKey.lift U) (fun z _ ↦ A z)) :
    ∀ z k, 1 ≤ k → (rawTotal m q h hh K e S A) z k / (N z : ℝ) =
      averageBalance J (ByKey.lift U) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) z k +
        Phase.Auto.charge B q h (rawTerm (ByKey.rawTests J U hh e fill pad A) S false) z k := by
  intro z k hk
  rw [rawTotal, raw_rate (J z) _ _ _ _ k (limit z)]
  let D := fun d ↦ (U z k d).original (hh z) (fill z) k (pad z) (e z)
    (stage (J z) k d (A z))
  refine raw_average (Plain.inputs m q h S bits z) (B := B z)
    Nat.zero_lt_one (one_mul (B z)).symm ((J z).nonempty (bits z)) (fun d ↦ D d false)
    _ (stageBalance J (ByKey.lift U) hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ A z) z k) ?_
  intro d
  obtain ⟨key⟩ := nonempty_of_isProbabilityMeasure (S z).pairs
  exact raw_identity k (fill z) (pad z) (v z) (room z) (independent z) (U z k d)
    (stage_limit _ _ d (limit z)) (reads z k hk d (fun _ ↦ key.1))

theorem flex_account (U : ByKey.Tagged P bits m q h N B) {A : Derived.Actors P bits m q}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (uniform : ∀ z, MeasurePreserving (enc z) (S z).keys (IdealSecret.uniform (bits z)))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (reads : Reads J U A) :
    ∀ z k, 1 ≤ k → (flexTotal hh K e S A enc decode) z k / (N z : ℝ) =
      averageBalance J U hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A z k +
        Phase.Auto.charge B q h (flexTerm (ByKey.flexTests J U hh e enc fill pad A) S false) z k := by
  intro z k hk
  rw [flexTotal, flex_rate (J z) _ _ _ _ k _ _ (limit z)]
  let D := fun d ↦ Policy.exported (U z k d) (hh z) (fill z) k (pad z) (e z) (enc z)
    (fun t ↦ stage (J z) k d (A z t))
  refine flex_average (Plain.inputs m q h S bits z) (B := B z)
    Nat.zero_lt_one (one_mul (B z)).symm ((J z).nonempty (bits z)) (fun d ↦ D d false)
    _ (stageBalance J U hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A z k) ?_
  intro d
  exact flex_identity k (fill z) (pad z) (v z) (room z) (independent z) (U z k d)
    (parse z) (uniform z) (fun t ↦ stage_limit _ _ d (limit z t)) (reads z k hk d)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
