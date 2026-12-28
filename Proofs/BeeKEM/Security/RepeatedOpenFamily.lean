module

public import Proofs.BeeKEM.Security.RepeatedEarly
public import Proofs.BeeKEM.Security.RepeatedFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit) (q : Nat → Nat)

def openFamily (fill : ∀ z, (P z).SK) (A : Players Bool P bits)
    (active : ∀ z, Active (q z)) : ProgramFamily P bits q :=
  fun z k ↦ permittedPrograms (e z) (fill z) (A z) k (active z)

variable {K e S q} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {tail : ∀ z, Fork.Tail (P z) (bits z)} {active : ∀ z, Active (q z)}

theorem open_correct_family (v : Dual.Consistent K S) (poly : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (scope : ∀ z, Series.PolicyOpen (tail z))
    (queries : ∀ z, Game.QueryBound (Series.player (tail z)) (q z + 1)) :
    let D := protocol K e S q
    (D.runs (fun z ↦ Series.player (tail z))).Correct D.experiment.law := by
  have p := (poly.add (PolyBound.const 1)).mul (poly.add (PolyBound.const 4))
  refine ⟨inferInstance, (protocol K e S q).observable_runs _, _, small.mul_poly p, ?_⟩
  intro z k _ b
  refine le_trans (measure_mono ?_)
    (open_failure (v z) (e z) (fixed z) (scope z) (queries z) k (fun _ ↦ b))
  exact fun _ bad ↦ Or.inl bad

theorem open_main (v : Dual.Consistent K S) (poly : PolyBound q) (fixed : Dual.Fixed S ε)
    (small : Negligible ε) (scope : ∀ z, Series.PolicyOpen (tail z))
    (queries : ∀ z, Game.QueryBound (Series.player (tail z)) (q z + 1))
    (ok : ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (q z),
      Covered (K z) (e z) k (Series.player (tail z)) (active z) x)
    (tests : Tests S q (openFamily e q fill (fun z ↦ Series.player (tail z)) active)) :
    let A := fun z ↦ Series.player (tail z)
    let D := protocol K e S q
    D.experiment.Indistinguishable A ∧ (D.runs A).Correct D.experiment.law := by
  exact ⟨confidential v poly queries
    (fun z k hk ↦ open_realizes (v z) (fill z) (ok z k hk)) tests,
    open_correct_family v poly fixed small scope queries⟩

theorem early_main (v : Dual.Consistent K S) (poly : PolyBound q) (fixed : Dual.Fixed S ε)
    (small : Negligible ε) {target : Nat → Bool}
    (early : ∀ z, Series.Early (target z) (tail z))
    (queries : ∀ z, Game.QueryBound (Series.player (tail z)) (q z + 1))
    (tests : Tests S q (openFamily e q fill (fun z ↦ Series.player (tail z))
      (fun z ↦ soleActive (q z) (target z)))) :
    let A := fun z ↦ Series.player (tail z)
    let D := protocol K e S q
    D.experiment.Indistinguishable A ∧ (D.runs A).Correct D.experiment.law :=
  open_main v poly fixed small (fun z ↦ (early z).policy) queries
    (fun z k _ ↦ ae_of_all _ fun x ↦ early_covered (K z) (e z) k x (early z) (queries z)) tests

end Proofs.BeeKEM.Security.Live.Repeated
