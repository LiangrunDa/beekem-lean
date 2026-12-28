module

public import Proofs.BeeKEM.Security.GuardBound
public import Proofs.BeeKEM.Security.RepeatedOpenFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated.Guard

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

abbrev ProgramFamily (P : Nat → Suite) (bits q : Nat → Nat) :=
  ∀ z, Nat → Programs (P z) (bits z) (q z)

def Tests (B : ProgramFamily P bits q) : Prop :=
  UniformSmall (fun z k ↦ ENNReal.ofReal |diff (average (hk (S z) (B z k)))|) ∧
  UniformSmall (fun z k ↦ ENNReal.ofReal |diff (average (se (S z) (B z k)))|) ∧
  UniformSmall (fun z k ↦ ENNReal.ofReal |diff (average (out (S z) (B z k)))|)

def family (fill : ∀ z, (P z).SK) (A : Players Bool P bits) : ProgramFamily P bits q :=
  fun z k ↦ programs (e z) (fill z) (A z) k (q z)

variable {K e S q} {A : Players Bool P bits} {ε : Nat → ℝ≥0∞}
    {B : ProgramFamily P bits q} {fill : ∀ z, (P z).SK}

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem Tests.small (tests : Tests S q B) :
    UniformSmall (fun z k ↦ ENNReal.ofReal (cost (S z) (B z k))) := by
  obtain ⟨a, b, c⟩ := tests
  refine (((a.add b).mul_poly (PolyBound.const 4)).add c).mono fun z k _ ↦ ?_
  unfold cost expense
  apply ENNReal.ofReal_add_le.trans
  apply add_le_add _ le_rfl
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  simp only [ENNReal.ofReal_ofNat, Nat.cast_ofNat]
  exact mul_le_mul_right ENNReal.ofReal_add_le _

variable {tail : ∀ z, Fork.Tail (P z) (bits z)}

theorem confidential (v : Dual.Consistent K S) (poly : PolyBound q)
    (ok : ∀ z, Series.PolicyOpen (tail z))
    (queries : ∀ z, Game.QueryBound (Series.player (tail z)) (q z + 1))
    (rep : ∀ z k, 1 ≤ k → Realizes (S z) (B z k) (K z) (e z) (Series.player (tail z)) k)
    (tests : Tests S q B) :
    (protocol K e S q).experiment.Indistinguishable (fun z ↦ Series.player (tail z)) := by
  have p := poly.add (PolyBound.const 1)
  have pp := (PolyBound.const 2).mul (p.mul p)
  refine ⟨(protocol K e S q).observable _, (tests.small.mul_poly pp).mono ?_⟩
  intro z k hk
  apply (ENNReal.ofReal_le_ofReal (reduce (v z) (rep z k hk) (ok z) (queries z))).trans
  rw [ENNReal.ofReal_mul (factor_pos _).le, factor_nat, ENNReal.ofReal_natCast, pow_two]

theorem main_ready (v : Dual.Consistent K S) (poly : PolyBound q) (fixed : Dual.Fixed S ε)
    (small : Negligible ε) (ok : ∀ z, Series.PolicyOpen (tail z))
    (queries : ∀ z, Game.QueryBound (Series.player (tail z)) (q z + 1))
    (prior : ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (q z), Ready (K z) (e z) k (tail z) x)
    (tests : Tests S q (family e q fill (fun z ↦ Series.player (tail z)))) :
    let A := fun z ↦ Series.player (tail z)
    let D := protocol K e S q
    D.experiment.Indistinguishable A ∧ (D.runs A).Correct D.experiment.law := by
  exact ⟨confidential v poly ok queries
    (fun z k hk ↦ realizes_ready (v z) (fill z) (ok z) (queries z) (prior z k hk)) tests,
    open_correct_family v poly fixed small ok queries⟩

theorem main (v : Dual.Consistent K S) (poly : PolyBound q) (fixed : Dual.Fixed S ε)
    (small : Negligible ε) (ok : ∀ z, Series.PolicyOpen (tail z))
    (queries : ∀ z, Game.QueryBound (Series.player (tail z)) (q z + 1))
    (cover : ∀ z u, Series.CoveredQueries u (tail z))
    (tests : Tests S q (family e q fill (fun z ↦ Series.player (tail z)))) :
    let A := fun z ↦ Series.player (tail z)
    let D := protocol K e S q
    D.experiment.Indistinguishable A ∧ (D.runs A).Correct D.experiment.law :=
  main_ready v poly fixed small ok queries (fun z k _ ↦ ae_of_all _ fun x i u r ↦
    ready_covered (K z) (e z) k u i r x (ok z) (cover z u)) tests

end Proofs.BeeKEM.Security.Live.Repeated.Guard
