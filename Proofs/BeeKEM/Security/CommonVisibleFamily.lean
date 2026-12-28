module

public import Proofs.BeeKEM.Security.CommonVisibleChoice
public import Proofs.BeeKEM.Security.CommonAutoTestBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible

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

open Adaptive.Prefix.Auto (OriginalGames DerivedGames)
open Residual (Close rawTotal flexTotal)
open Lottery (small_add)
open AllowedTargets (combine)

abbrev Originals (P : Nat → Suite) (X : Nat → Type) (m q h L : Nat → Nat) :=
  ∀ z : Nat, Nat → Fin (L z) → Original (P z) (m z) (q z) (h z) (X z)

abbrev Variants (P : Nat → Suite) (X : Nat → Type) (m q h L : Nat → Nat) :=
  ∀ z : Nat, Nat → Fin (L z) → Tagged (P z) (m z) (q z) (h z) (X z)

section Programs

variable (J : Meter.Designs X m q L M) (hh : ∀ z, 0 < h z)
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))

def rawSeries (pick : Originals P X m q h L) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (A : Actors P bits m) :
    Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (fun z ↦ L z * budget q z) :=
  fun z k ↦ combine (rawSet (J z k) (pick z k) (hh z) (e z) (fill z) (A z) (pad z))

def flexSeries (pick : Variants P X m q h L) (enc : ∀ z, (P z).DK → Bits (bits z))
    (A : Derived.Actors P bits m q) :
    Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (fun z ↦ L z * budget q z) :=
  fun z k ↦ combine (flexSet (J z k) (pick z k) (hh z) (enc z) (fill z) (A z) (pad z))

end Programs

variable [∀ z, Countable (X z)] {R : Routes P X m q h} {J : Meter.Designs X m q L M}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pb : PolyBound B) (positive : ∀ z, 0 < M z) (size : ∀ z, L z = M z * B z)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z+2) < h z)

include v pm pq ph pb positive size fixed small room

theorem raw_one {A : Actors P bits m} {pick : Originals P X m q h L}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (valid : Valid R J S (fun z _ ↦ A z))
    (choose : ∀ z k, 1 ≤ k → ∀ r, RawReady (R z k) (branch (J z k) r) (K z) (pick z k r))
    (G : OriginalGames m q h L S e) (fit : G.Runs (rawSeries J hh fill pad pick e A)) :
    Close (rawTotal m q h hh K e S A)
      (residual R J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z)) ∧
      Reliable m q h hh K e S A := by
  have tests := G.small v pm pq ph fit
    (fun z k _ j b ↦ aligned (branch (J z k) (finProdFinEquiv.symm j).1)
      (pick z k (finProdFinEquiv.symm j).1)
      (hh z) (e z) (fill z) k (A z) (pad z) (finProdFinEquiv.symm j).2 b)
    (fun _ _ _ _ _ ↦ rfl)
  refine ⟨?_, reliable_of_queries m q h hh K e S v pm pq ph fixed small limit
    (fun z ↦ (room z).le)⟩
  refine Common.scale pq ph pb (small_add (small_add tests.keys tests.cipher) tests.final) ?_
  intro z k hk
  exact original (fill z) (pad z) (v z) (room z) (positive z) (size z)
    (tests.independent z) (valid z k hk).1 (limit z)
    (valid z k hk).2 (choose z k hk)

theorem flex_one {A : Derived.Actors P bits m q} {pick : Variants P X m q h L}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (valid : Valid R J S A)
    (choose : ∀ z k, 1 ≤ k → ∀ r, FlexReady (R z k) (branch (J z k) r) (K z) (pick z k r))
    (G : DerivedGames m q h S enc) (fit : G.Runs (flexSeries J hh fill pad pick enc A)) :
    Close (flexTotal hh K e S A enc decode)
      (residual R J hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  have tests := G.small v pm pq ph fit
  refine ⟨?_, Derived.reliable_of_queries v pm pq ph fixed small limit
    (fun z ↦ (room z).le)⟩
  refine Common.scale pq ph pb (small_add tests.keys tests.cipher) ?_
  intro z k hk
  exact exported (fill z) (pad z) (v z) (room z) (positive z) (size z)
    (tests.independent z) (valid z k hk).1 (parse z) (G.uniformKey z) (limit z)
    (valid z k hk).2 (choose z k hk)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible
