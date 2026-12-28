module

public import Proofs.BeeKEM.Security.LotteryFinite
public import Proofs.BeeKEM.Security.ResidualFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L M B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual

abbrev Strategies (m q L M : Nat → Nat) := ∀ z k, Design (m z) (q z) k (L z) (M z)

def rules (J : Strategies m q L M) : Rules m := fun z k ↦ (J z k).ok

theorem small_add {a b : Amount} (ha : UniformSmall (magnitude a)) (hb : UniformSmall (magnitude b)) :
    UniformSmall (magnitude (fun z k ↦ a z k + b z k)) := by
  refine (ha.add hb).mono fun z k _ ↦ ?_
  exact (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ENNReal.ofReal_add_le

theorem scale {a g c : Amount} (pq : PolyBound q) (ph : PolyBound h) (pb : PolyBound B)
    (hs : UniformSmall (magnitude c))
    (eq : ∀ z k, 1 ≤ k → a z k = g z k +
      2 * (((q z+1)*B z : Nat) : ℝ) * ((q z+1 : Nat) : ℝ) * h z * c z k) : Close a g := by
  have p := pq.add (PolyBound.const 1)
  have poly := (((PolyBound.const 2).mul (p.mul pb)).mul p).mul ph
  refine (hs.mul_poly poly).mono fun z k hk ↦ ?_
  have cast : 2 * (((q z+1)*B z : Nat) : ℝ) * ((q z+1 : Nat) : ℝ) * h z =
      ((2 * ((q z+1)*B z) * (q z+1) * h z : Nat) : ℝ) := by simp
  simp only [magnitude, eq z k hk, add_sub_cancel_left, cast, abs_mul, Nat.abs_cast,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((2 * ((q z+1)*B z) * (q z+1) * h z : Nat) : ℝ)),
    ENNReal.ofReal_natCast, le_refl]

def rawPlans (J : Strategies m q L M) (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Actors P bits m) (pad : ∀ z, Bits (bits z)) :
    RawGroups.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (budget q) L :=
  fun z k ↦ rawSet (J z k) (hh z) (e z) (fill z) (A z) (pad z)

def flexPlans (J : Strategies m q L M) (hh : ∀ z, 0 < h z) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Derived.Actors P bits m q) (pad : ∀ z, Bits (bits z)) :
    FlexGroups.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (budget q) L :=
  fun z k ↦ flexSet (J z k) (hh z) (enc z) (fill z) (A z) (pad z)

variable {J : Strategies m q L M} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)}

theorem raw_of_tests {A : Actors P bits m}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * B z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z, Game.QueryBound (A z) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (scope : ∀ z k, 1 ≤ k →
      Covered (J z k) (hh z) (K z) (e z) Data.unchanged (S z) (fun _ ↦ A z))
    (tests : RawGroups.Small (rawPlans J hh e fill A pad) (Plain.inputs m q h S bits)) :
    Close (rawTotal m q h hh K e S A) (rawPart q (rules J) hh K e S A) ∧ Reliable m q h hh K e S A := by
  refine ⟨?_, reliable_of_queries m q h hh K e S v pm pq ph fixed small limit (fun z ↦ (room z).le)⟩
  refine scale pq ph pb (small_add (small_add tests.keys tests.cipher) tests.final) ?_
  intro z k hk
  exact raw_signed (fill z) (pad z) (v z) (room z) (positive z) (size z)
    (tests.independent z) (limit z) (scope z k hk)

variable {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem flex_of_tests (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * B z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (scope : ∀ z k, 1 ≤ k →
      Covered (J z k) (hh z) (K z) (e z) (Derived.transform (enc z) (decode z)) (S z) (A z))
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (tests : FlexGroups.Small (flexPlans J hh enc fill A pad) (Plain.inputs m q h S bits)) :
    Close (flexTotal hh K e S A enc decode) (flexPart (rules J) hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  refine ⟨?_, Derived.reliable_of_queries v pm pq ph fixed small limit (fun z ↦ (room z).le)⟩
  refine scale pq ph pb (small_add tests.base.keys tests.base.cipher) ?_
  intro z k hk
  exact flex_signed (fill z) (pad z) (v z) (room z) (positive z) (size z)
    (tests.base.independent z) (parse z) (limit z) (scope z k hk) (uniformKey z)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery
