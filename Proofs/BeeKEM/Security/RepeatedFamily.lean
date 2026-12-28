module

public import Proofs.BeeKEM.Security.RepeatedCorrect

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

noncomputable def protocol :=
  Concurrent.protocol (fun z ↦ generate (q z) (K z) (e z)) (fun z ↦ draws (S z) (q z))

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

theorem confidential (v : Dual.Consistent K S) (poly : PolyBound q)
    (queries : ∀ z, Game.QueryBound (A z) (q z + 1))
    (rep : ∀ z k, 1 ≤ k → Realizes (S z) (B z k) (K z) (e z) (A z) k)
    (tests : Tests S q B) :
    (protocol K e S q).experiment.Indistinguishable A := by
  have p := (PolyBound.const 2).mul (poly.add (PolyBound.const 1))
  refine ⟨(protocol K e S q).observable A, (tests.small.mul_poly p).mono ?_⟩
  intro z k hk
  apply (ENNReal.ofReal_le_ofReal (reduce (v z) (rep z k hk) (queries z))).trans
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * ((q z + 1 : Nat) : ℝ)),
    ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, ENNReal.ofReal_natCast]

theorem correct_family (v : Dual.Consistent K S) (poly : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (scope : ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (q z), Allowed (K z) (e z) k (A z) x) :
    ((protocol K e S q).runs A).Correct (protocol K e S q).experiment.law := by
  have p := (poly.add (PolyBound.const 1)).mul (poly.add (PolyBound.const 4))
  refine ⟨inferInstance, (protocol K e S q).observable_runs A, _, small.mul_poly p, ?_⟩
  intro z k hk b
  refine le_trans (measure_mono ?_) (failure_le (v z) (fixed z) (scope z k hk) (fun _ ↦ b))
  exact fun _ bad ↦ Or.inl bad

theorem main (v : Dual.Consistent K S) (poly : PolyBound q) (fixed : Dual.Fixed S ε)
    (small : Negligible ε) {tail : ∀ z, Fork.Tail (P z) (bits z)}
    (scope : ∀ z, Series.Policy (tail z))
    (queries : ∀ z, Game.QueryBound (Series.player (tail z)) (q z + 1))
    (tests : Tests S q (family e q fill (fun z ↦ Series.player (tail z)))) :
    let A := fun z ↦ Series.player (tail z)
    let D := protocol K e S q
    D.experiment.Indistinguishable A ∧ (D.runs A).Correct D.experiment.law := by
  have ok (z k : Nat) : ∀ᵐ x ∂draws (S z) (q z),
      Allowed (K z) (e z) k (Series.player (tail z)) x :=
    ae_of_all _ fun x ↦ allowed (K z) (e z) k x (scope z) (queries z)
  exact ⟨confidential v poly queries
    (fun z k _ ↦ realizes (v z) (fill z) (ok z k)) tests,
    correct_family v poly fixed small (fun z k _ ↦ ok z k)⟩

end Proofs.BeeKEM.Security.Live.Repeated
