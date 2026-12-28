module

public import Proofs.BeeKEM.Security.CommonRouteMenu
public import Proofs.BeeKEM.Security.CommonCostRouteFamily
public import Proofs.BeeKEM.Security.CommonReduction

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L M B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

abbrev Routes (P : Nat → Suite) (X : Nat → Type) (m q h : Nat → Nat) :=
  ∀ z : Nat, Nat → Branch (P z) (m z) (q z) (h z) (X z)

section Values

variable (R : Routes P X m q h) (J : Meter.Designs X m q L M)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

noncomputable def residual : Residual.Amount :=
  fun z k ↦ gap (R z k) (J z k) (S z) (A z) (hh z) (K z) (e z) (f z)

def Valid : Prop := ∀ z k, 1 ≤ k →
  Uniform (R z k) (J z k) ∧ Reads (R z k) (J z k) (S z) (A z)

def Complete : Prop := ∀ z k, 1 ≤ k →
  Full (R z k) (J z k) (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (A z) (S z)

end Values

open Residual (Amount magnitude Close rawTotal flexTotal)
open Lottery (small_add)

variable [∀ z, Countable (X z)]
    {R : Routes P X m q h} {J : Meter.Designs X m q L M}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

theorem raw_of_tests {A : Actors P bits m} {pick : Meter.Originals P X m q h L}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * B z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z, Game.QueryBound (A z) (q z + 1)) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (valid : Valid R J S (fun z _ ↦ A z))
    (choose : ∀ z k, 1 ≤ k → ∀ r, RawMatch (R z k) (branch (J z k) r) (K z) (pick z k r))
    (tests : Direct.Small (Meter.rawSeries J pick hh e fill pad A) (Plain.inputs m q h S bits)) :
    Close (rawTotal m q h hh K e S A) (residual R J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z)) ∧
      Reliable m q h hh K e S A := by
  refine ⟨?_, reliable_of_queries m q h hh K e S v pm pq ph fixed small limit
    (fun z ↦ (room z).le)⟩
  refine Common.scale pq ph pb (small_add (small_add tests.keys tests.cipher) tests.final) ?_
  intro z k hk
  exact original (fill z) (pad z) (v z) (room z) (positive z) (size z)
    (tests.independent z) (valid z k hk).1 (limit z)
    (valid z k hk).2 (choose z k hk)

variable {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK} {pick : Meter.Tagged P X m q h L}

theorem flex_of_tests (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * B z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z + 1)) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (valid : Valid R J S A)
    (choose : ∀ z k, 1 ≤ k → ∀ r, FlexMatch (R z k) (branch (J z k) r) (K z) (pick z k r))
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (tests : Flex.Small (Meter.flexSeries J pick hh enc fill pad A) (Plain.inputs m q h S bits)) :
    Close (flexTotal hh K e S A enc decode) (residual R J hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  refine ⟨?_, Derived.reliable_of_queries v pm pq ph fixed small limit
    (fun z ↦ (room z).le)⟩
  refine Common.scale pq ph pb (small_add tests.keys tests.cipher) ?_
  intro z k hk
  exact exported (fill z) (pad z) (v z) (room z) (positive z) (size z)
    (tests.independent z) (valid z k hk).1 (parse z) (uniformKey z) (limit z)
    (valid z k hk).2 (choose z k hk)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route
