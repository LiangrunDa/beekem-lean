module

public import Proofs.BeeKEM.Security.OracleRoundTripGap
public import Proofs.BeeKEM.Security.OracleRoundTripDraw
public import Proofs.BeeKEM.Security.WideExportFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

namespace RoundTrip

open Batch.Path (Sources)
open Live.Wide
open Live.Phase.Learning.Meter (Primitive)

open SingleChallenge
open Live Live.Wide.Correct Batch.Path

variable {P : Suite} {n m q h : Nat}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable {S : Sources P Unit} {K : Keys P}
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem all_runs (hh : 0 < h) (v : Two.Consistent S K) (e : P.SK ↪ Bits n)
    (root : Marginal S) (room : Nat.clog 2 (q+2) ≤ h)
    (A : Coins (Draw P m q h) (Bits n) → Player P n m)
    (queries : ∀ ω, Game.QueryBound (A ω) (q+1)) (k : Nat) (w : Nat → Bool) :
    let D := (generate m q h hh K e).controller
    law (draws S m q h) (uniform n) {ω | ¬ (D.final (A ω) k w ω).Correct ∨
      (D.source.game.run (A ω) k w ω).autoWin = true} ≤
      (((q+1)*h*count m q h : Nat) : ℝ≥0∞) * actualError S := by
  have left : MeasurePreserving Prod.fst (law (draws S m q h) (uniform n)) (draws S m q h) :=
    measurePreserving_fst
  have le := bad root m q h
  rw [← left.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet] at le
  refine le_trans (measure_mono_ae ?_) le
  refine (left.quasiMeasurePreserving.ae (valid S m q h v)).mono fun ω ok failure good ↦ ?_
  have success := correct hh ok good
    (in_range_of_queries (D := generate m q h hh K e) (k := k) (queries ω) room ω w)
  exact failure.elim (fun no ↦ no success.1)
    (fun he ↦ Bool.false_ne_true (success.2.symm.trans he))

section Families

variable {P : Nat → Suite} {bits m q h : Nat → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {T : Primitive P}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (root : ∀ z, Marginal (S z)) (avg : Negligible (fun z ↦ actualError (S z)))
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)

include v pm pq ph root avg room

theorem raw {A : Actors P bits m} (limit : ∀ z, Game.QueryBound (A z) (q z+1)) :
    Reliable m q h hh K e S A := by
  refine ⟨_,avg.mul_poly (factor_poly pm pq ph),fun z k _ w ↦ ?_⟩
  exact all_runs (hh z) (v z) (e z) (root z) (room z) (fun _ ↦ A z)
    (fun _ ↦ limit z) k w

theorem flex {A : Derived.Actors P bits m q} (limit : ∀ z t, Game.QueryBound (A z t) (q z+1)) :
    Derived.Reliable m q h hh K e S A enc decode := by
  refine ⟨_,avg.mul_poly (factor_poly pm pq ph),fun z k _ w ↦ ?_⟩
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let f : Live.Transform (Draw (P z) (m z) (q z) (h z)) (bits z) :=
    Derived.transform (enc z) (decode z)
  have bound := all_runs (hh z) (v z) (e z) (root z) (room z)
    (fun ω ↦ D.adapt f k ω.1 w (A z (Derived.tags ω.1)))
    (fun ω ↦ D.adapt_bound f k ω.1 w (limit z (Derived.tags ω.1))) k w
  refine le_trans (measure_mono ?_) bound
  intro ω
  simp only [Set.mem_ofPred_eq, Live.Data.adapt_final, Live.Data.adapt_run]
  exact id

end Families

end RoundTrip

end Proofs.BeeKEM.Security.Oracle.RandomBits
