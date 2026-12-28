module

public import Proofs.BeeKEM.Security.PhaseCostPruneLocal
public import Proofs.BeeKEM.Security.WideProtocol
public import Proofs.BeeKEM.Security.LiveTaggedSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Setup

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Oracle.RandomBits
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h : Nat → Nat} (A : Setup P bits)

open SingleChallenge

variable (m q h : Nat → Nat) (hh : ∀ z, 0 < h z)

def Works (z : Nat) (x : Draw (P z) (m z) (q z) (h z)) : Prop :=
  let D := generate (m z) (q z) (h z) (hh z) (A.K z) (A.e z)
  ∀ y : Nat → Bits (bits z), ∀ k : Nat, ∀ w : Nat → Bool,
  ∀ B : Wide.Player (P z) (bits z) (m z), Game.QueryBound B (q z+1) →
    ((D.controller.final B k w (x,y)).Correct ∧
      (D.controller.source.game.run B k w (x,y)).autoWin = false) ∧
    ∀ f : Transform (Draw (P z) (m z) (q z) (h z)) (bits z),
      (D.derivedFinal f B k w (x,y)).Correct ∧ ((D.derived f).game.run B k w (x,y)).autoWin = false

theorem works_of_good (z : Nat) (room : Nat.clog 2 (q z+2) ≤ h z)
    {x : Draw (P z) (m z) (q z) (h z)}
    (v : Valid (A.K z) x) (good : Correct.Good x) : A.Works m q h hh z x := by
  let D := generate (m z) (q z) (h z) (hh z) (A.K z) (A.e z)
  intro y k w B limit
  have all (Y : Wide.Player (P z) (bits z) (m z)) (bound : Game.QueryBound Y (q z+1)) :=
    Correct.correct (e := A.e z) (hh z) (ω := (x,y)) v good
      (Correct.in_range_of_queries (D := D) (k := k) bound room (x,y) w)
  refine ⟨all B limit,fun f ↦ ?_⟩
  rw [Data.adapt_final,Data.adapt_run]
  exact all _ (D.adapt_bound f k x w limit)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

theorem exception (z : Nat) (room : Nat.clog 2 (q z+2) ≤ h z) :
    draws (A.S z) (m z) (q z) (h z) {x | ¬ A.Works m q h hh z x} ≤
      (((q z+1)*h z*Wide.count (m z) (q z) (h z) : Nat) : ℝ≥0∞) * A.honestError z := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  rw [A.honest_eq]
  refine le_trans (measure_mono_ae ?_) (RoundTrip.bad
    (RoundTrip.marginal (A.independent z)) (m z) (q z) (h z))
  exact (valid _ _ _ _ (A.consistent z)).mono fun _ v fail good ↦
    fail (A.works_of_good m q h hh z room v good)

variable {m q h}

theorem simultaneous (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible A.honestError) :
    Negligible (fun z ↦ draws (A.S z) (m z) (q z) (h z) {x | ¬ A.Works m q h hh z x}) :=
  (small.mul_poly (Correct.factor_poly pm pq ph)).mono fun z ↦
    A.exception m q h hh z (room z)

theorem simultaneous_of_check [∀ z, MeasurableSingletonClass (P z).DK]
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : A.Fast) (hk : A.Check) (correct : Negligible A.error) :
    Negligible (fun z ↦ draws (A.S z) (m z) (q z) (h z) {x | ¬ A.Works m q h hh z x}) :=
  A.simultaneous hh pm pq ph room (A.from_check ok hk correct)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Setup
