module

public import Proofs.BeeKEM.Security.PhaseAutoAudit
public import Proofs.BeeKEM.Security.PhaseJoin
public import Proofs.BeeKEM.Security.PhaseAutoError

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)

variable {X : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h N L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual (Amount rawTotal flexTotal magnitude)
variable (J : Cuts q N)

section Values

variable (U : Tagged P X bits m q N L)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

noncomputable def stageMiss (z k : Nat) (d : Seed (bits z) (N z) (q z+1)) : ℝ :=
  expected (U.menu z k d) k (U.initial z k d) (U.look z k d)
    (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
    (fun t ↦ stage (J z) k d (A z t)) (S z)

noncomputable def averageMiss : Amount := fun z k ↦ mean (stageMiss J U hh K e S f A z k)

def Low : Prop := UniformSmall (magnitude (averageMiss J U hh K e S f A))

end Values

noncomputable def charge (L q h : Nat → Nat) (a : Amount) : Amount :=
  fun z k ↦ 2 * (L z : ℝ) * ((q z+1 : Nat) : ℝ) * h z * a z k

noncomputable def rawTerm
    (T : Bool → Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ width bits q N L z * Wide.budget q z))
    (S : ∀ z, Sources (P z) Unit) (b : Bool) : Amount :=
  fun z k ↦ rawDelta (Plain.inputs m q h S bits z) (T b z k)

noncomputable def flexTerm
    (T : Bool → Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ width bits q N L z * Wide.budget q z))
    (S : ∀ z, Sources (P z) Unit) (b : Bool) : Amount :=
  fun z k ↦ flexDelta (Plain.inputs m q h S bits z) (T b z k)

def Estimate (N q h L : Nat → Nat) (a : Amount) (cost : Bool → Amount)
    (risk miss : Amount) : Prop :=
  ∀ z k, 1 ≤ k → Bounds (a z k / (N z : ℝ))
    (charge L q h (cost false) z k) (charge L q h (cost true) z k)
    (risk z k) (miss z k)

variable [∀ z, Countable (X z)]
variable (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (v : Dual.Consistent K S)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
include v room independent

theorem raw_estimate (U : Basic P X bits m q N L) {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1)) :
    Estimate N q h L (rawTotal m q h hh K e S A)
      (rawTerm (rawTests J U hh e fill pad A) S)
      (averageError J (lift U) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z))
      (averageMiss J (lift U) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z)) := by
  intro z k _
  rw [rawTotal, raw_rate (J z) _ _ _ _ k (limit z)]
  let D := fun d ↦ raw (U.menu z k d) k (U.initial z k d ()) (U.look z k d ()) (hh z)
    (e z) (fill z) (pad z) (stage (J z) k d (A z))
  refine merge_raw (Plain.inputs m q h S bits z) ((J z).nonempty (bits z)) D _ _ _ ?_
  intro d
  exact raw_bounds _ _ (fill z) (pad z) (v z) (room z) (independent z)
    _ _ (stage_limit _ _ d (limit z))

theorem flex_estimate (U : Tagged P X bits m q N L) {A : Derived.Actors P bits m q}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (uniform : ∀ z, MeasurePreserving (enc z) (S z).keys (IdealSecret.uniform (bits z)))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1)) :
    Estimate N q h L (flexTotal hh K e S A enc decode)
      (flexTerm (flexTests J U hh enc fill pad A) S)
      (averageError J U hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A)
      (averageMiss J U hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A) := by
  intro z k _
  rw [flexTotal, flex_rate (J z) _ _ _ _ k _ _ (limit z)]
  let D := fun d ↦ flex (U.menu z k d) k (U.initial z k d) (U.look z k d) (hh z)
    (enc z) (fill z) (pad z) (fun t ↦ stage (J z) k d (A z t))
  refine merge_flex (Plain.inputs m q h S bits z) ((J z).nonempty (bits z)) D _ _ _ ?_
  intro d
  exact flex_bounds _ _ (fill z) (pad z) (v z) (room z) (independent z)
    _ _ (parse z) (uniform z) (fun t ↦ stage_limit _ _ d (limit z t))

end Proofs.BeeKEM.Security.Live.Phase.Auto
