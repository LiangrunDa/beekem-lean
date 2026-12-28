module

public import Proofs.BeeKEM.Security.CommonMassConcrete
public import Proofs.BeeKEM.Security.CommonOneKey

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Mass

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
open Lottery (small_add)

def rawPlans (J : Series m q L M) (p : Rules m) (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Actors P bits m) (pad : ∀ z, Bits (bits z)) :
    Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z) :=
  fun z k ↦ AllowedTargets.combine (rawSet (J z k) (p z k) (hh z) (e z) (fill z) (A z) (pad z))

def flexPlans (J : Series m q L M) (p : Rules m) (hh : ∀ z, 0 < h z) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Derived.Actors P bits m q) (pad : ∀ z, Bits (bits z)) :
    Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z) :=
  fun z k ↦ AllowedTargets.combine (flexSet (J z k) (p z k) (hh z) (enc z) (fill z) (A z) (pad z))

section Values

variable (J : Series m q L M) (p : Rules m) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)

noncomputable def rawRisk (A : Actors P bits m) : Amount :=
  fun z k ↦ risk (J z k) (p z k) (hh z) (K z) (e z) Data.unchanged (S z) (fun _ ↦ A z)

noncomputable def rawDelta (A : Actors P bits m) : Amount :=
  fun z k ↦ diff (coverage (J z k) (p z k) (hh z) (K z) (e z) Data.unchanged (S z) (fun _ ↦ A z))

variable (A : Derived.Actors P bits m q) (enc : ∀ z, (P z).DK → Bits (bits z))
    (decode : ∀ z, Bits (bits z) → (P z).SK)

noncomputable def flexRisk : Amount :=
  fun z k ↦ risk (J z k) (p z k) (hh z) (K z) (e z)
    (Derived.transform (enc z) (decode z)) (S z) (A z)

noncomputable def flexDelta : Amount :=
  fun z k ↦ diff (coverage (J z k) (p z k) (hh z) (K z) (e z)
    (Derived.transform (enc z) (decode z)) (S z) (A z))

end Values

theorem controlled {a g d c : Amount}
    (pq : PolyBound q) (ph : PolyBound h) (pb : PolyBound B)
    (ht : UniformSmall (magnitude c)) (hr : UniformSmall (magnitude g))
    (le : ∀ z k, 1 ≤ k → |a z k| ≤ g z k + |d z k|)
    (eq : ∀ z k, 1 ≤ k → d z k =
      2 * (B z : ℝ) * ((q z+1 : Nat) : ℝ) * h z * c z k) :
    UniformSmall (magnitude a) := by
  have tiny : Close d (fun _ _ ↦ 0) :=
    Common.scale pq ph pb ht fun z k hk ↦ (eq z k hk).trans (zero_add _).symm
  unfold Close at tiny
  simp only [sub_zero] at tiny
  refine (hr.add tiny).mono fun z k hk ↦ ?_
  exact (ENNReal.ofReal_le_ofReal ((le z k hk).trans (add_le_add
    (le_abs_self _) le_rfl))).trans ENNReal.ofReal_add_le

variable {J : Series m q L M} {p : Rules m} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)}

theorem raw_part {A : Actors P bits m}
    (v : Dual.Consistent K S) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * B z)
    (limit : ∀ z, Game.QueryBound (A z) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (valid : ∀ z k, 1 ≤ k → ∃ use, Strong (J z k) (p z k) use ∧ Public.Reads use (A z))
    (rare : UniformSmall (magnitude (rawRisk J p hh K e S A)))
    (tests : Direct.Small (rawPlans J p hh e fill A pad) (Plain.inputs m q h S bits)) :
    UniformSmall (magnitude (rawPart q (rules J) hh K e S A)) := by
  refine controlled (d := rawDelta J p hh K e S A) pq ph pb (small_add (small_add tests.keys tests.cipher) tests.final) rare ?_ ?_
  · intro z k hk
    obtain ⟨_,good,_⟩ := valid z k hk
    exact gap_le good
  · intro z k hk
    obtain ⟨_,good,reads⟩ := valid z k hk
    exact raw_signed good (fill z) (pad z) (v z) (room z) (positive z) (size z)
      (tests.independent z) (limit z) reads

variable {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem flex_part (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * B z)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (valid : ∀ z k, 1 ≤ k → ∃ use, Strong (J z k) (p z k) use ∧ ∀ t, Public.Reads use (A z t))
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (rare : UniformSmall (magnitude (flexRisk J p hh K e S A enc decode)))
    (tests : Flex.Small (flexPlans J p hh enc fill A pad) (Plain.inputs m q h S bits)) :
    UniformSmall (magnitude (flexPart (rules J) hh K e S A enc decode)) := by
  refine controlled (d := flexDelta J p hh K e S A enc decode) pq ph pb (small_add tests.keys tests.cipher) rare ?_ ?_
  · intro z k hk
    obtain ⟨_,good,_⟩ := valid z k hk
    exact gap_le good
  · intro z k hk
    obtain ⟨_,good,reads⟩ := valid z k hk
    exact flex_signed good (fill z) (pad z) (v z) (room z) (positive z) (size z)
      (tests.independent z) (parse z) (limit z) reads (uniformKey z)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Mass
