module

public import Proofs.BeeKEM.Security.CommonPackComponents
public import Proofs.BeeKEM.Security.CommonRouteRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

section Finite

variable {Ω : Type} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]

theorem integrate (F : Fin B → Ω → Bool) :
    ∑ i, μ.real {ω | F i ω = true} = ∫ ω, ∑ i, bit (F i ω) ∂μ := by
  classical
  let T := fun i ↦ {ω | F i ω = true}
  have meas : ∀ i, MeasurableSet (T i) := fun i ↦ (Set.to_countable _).measurableSet
  have int : ∀ i ∈ Finset.univ, Integrable ((T i).indicator (1 : Ω → ℝ)) μ :=
    fun i _ ↦ (integrable_const _).indicator (meas i)
  change ∑ i, μ.real (T i) = _
  simp_rw [← integral_indicator_one (μ := μ) (meas _)]
  rw [← integral_finsetSum _ int]
  simp only [T,Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,bit]

theorem equate (F : Fin B → Ω → Bool) (active : Fin L → Bool) (H : Fin L → Ω → Bool)
    (eq : ∀ᵐ ω ∂μ, ∑ i, bit (F i ω) = ∑ r, bit (active r && H r ω)) :
    ∑ i, μ.real {ω | F i ω = true} =
      ∑ r, if active r then μ.real {ω | H r ω = true} else 0 := by
  rw [integrate]
  refine (integral_congr_ae eq).trans ?_
  rw [← integrate μ (fun r ω ↦ active r && H r ω)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  cases act : active r <;> simp

end Finite

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

theorem reserve_agrees (S : Sources P Unit) {K : Keys P} (v : Two.Consistent S K) :
    ∀ᵐ w ∂Plain.reserve S n m q h, Agrees w.1.1.1 := by
  let μ := draws S m q h
  let t := Position.block (uniform n) (q+1)
  have drop : MeasurePreserving Prod.fst (Plain.reserve S n m q h) (sideLaw S n m q h) :=
    measurePreserving_fst
  have mid : MeasurePreserving Prod.fst (sideLaw S n m q h) (μ.prod t) := measurePreserving_fst
  have fst : MeasurePreserving Prod.fst (μ.prod t) μ := measurePreserving_fst
  exact ((fst.comp (mid.comp drop)).quasiMeasurePreserving.ae (Wide.valid S m q h v)).mono
    fun _ valid ↦ agrees_of_valid valid

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
namespace Components

variable (J : Fin L → Component m q) (k : Nat) (R : Decoder P n m q h L B)
    (hh : 0 < h) (fill : P.SK) (pad : Bits n) (S : Sources P Unit)
    (j : Slot q) (b : Bool)

local notation "T" => Plain.supply S n m q h

theorem raw_mass {e : P.SK ↪ Bits n} {A : Player P n m}
    {K : Keys P} (v : Two.Consistent S K)
    (ok : Conforms R (active J k hh (plain e) fill (fun _ ↦ A) pad)) (c : Nat) :
    ∑ i, (original J k R hh fill pad e A i j b).prob T c =
      ∑ r, if (J r).mask.row j then (Common.rawCells (J r) hh e fill k A pad j b).prob T c else 0 := by
  let _ : Countable (Plain.Trial P n m q h) := Route.rawCount
  let _ : MeasurableSingletonClass (Plain.Trial P n m q h) := Route.rawMeas
  exact equate (Raw.samples T n h (count m q h))
    (fun i ↦ (original J k R hh fill pad e A i j b).run c)
    (fun r ↦ (J r).mask.row j) (fun r ↦ (Common.rawCells (J r) hh e fill k A pad j b).run c)
    (((Plain.side_preserving S n m q h).quasiMeasurePreserving.ae
      (reserve_agrees S v)).mono fun w clean ↦ original_count _ _ _ _ _ _ j b ok c w clean)

theorem flex_mass {enc : P.DK → Bits n} {A : Derived.Tagged P n m q}
    {K : Keys P} (v : Two.Consistent S K)
    (ok : Conforms R (active J k hh (derived enc) fill A pad)) (c : Nat) :
    ∑ i, (exported J k R hh fill pad enc A i j b).prob T c =
      ∑ r, if (J r).mask.row j then (Common.flexCells (J r) hh enc fill k A pad j b).prob T c else 0 := by
  let _ : Countable (FlexTrial P n m q h) := Route.flexCount
  let _ : MeasurableSingletonClass (FlexTrial P n m q h) := Route.flexMeas
  exact equate (Flex.samples T n h (count m q h))
    (fun i ↦ (exported J k R hh fill pad enc A i j b).run c)
    (fun r ↦ (J r).mask.row j) (fun r ↦ (Common.flexCells (J r) hh enc fill k A pad j b).run c)
    (((sideFlex_preserving S n m q h).quasiMeasurePreserving.ae
      (reserve_agrees S v)).mono fun w clean ↦ exported_count _ _ _ _ _ _ j b ok c w clean)

end Components

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
