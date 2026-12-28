module

public import Proofs.BeeKEM.Security.CommonSampleFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L M B u a w r : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Compile (Catalog Schedule)
open Residual
open Lottery (small_add)

variable {C : Catalog m q w} {use : Schedule m} {p : Rules m} {size : ∀ z, 0 < L z}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

theorem raw_of_tests {A : Actors P bits m}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z, Game.QueryBound (A z) (q z + 1)) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (eligible : Eligible p) (reads : ∀ z k, 1 ≤ k → Public.Reads (accesses (use z k)) (A z))
    (tiny : UniformSmall (magnitude (charge C use p size hh K e (fun _ ↦ Data.unchanged) S (fun z _ ↦ A z))))
    (tests : Direct.Small (Compile.Selected.rawPlans C use size hh e fill pad A) (Plain.inputs m q h S bits))
    (probes : Direct.Small (Compile.Selected.rawProbes C use p size hh e fill pad A) (Plain.inputs m q h S bits)) :
    UniformSmall (advantage m q h hh K e S A) ∧
      Reliable m q h hh K e S A := by
  have eq : Close (rawTotal m q h hh K e S A) (part C use size hh K e (fun _ ↦ Data.unchanged) S (fun z _ ↦ A z)) := by
    refine Common.scale pq ph pl (small_add (small_add tests.keys tests.cipher) tests.final) ?_
    intro z k hk
    exact raw_signed (sample (C z k) (size z)) k (use z k) (fill z) (pad z) (v z)
      (room z) (full (C z k) (L z)) (tests.independent z) (limit z) (reads z k hk)
  refine ⟨eq.transfer ?_, reliable_of_queries m q h hh K e S v pm pq ph fixed small limit
    (fun z ↦ (room z).le)⟩
  refine Mass.controlled (d := delta C use p size hh K e (fun _ ↦ Data.unchanged) S (fun z _ ↦ A z))
    pq ph pl (small_add (small_add probes.keys probes.cipher) probes.final) tiny ?_ ?_
  · intro z k hk
    exact transfer (sample (C z k) (size z)) k (use z k) (p z k)
      _ _ _ _ _ _ (full (C z k) (L z)) (eligible z k hk)
  · intro z k hk
    exact raw_monitored (sample (C z k) (size z)) k (use z k) (p z k) (fill z) (pad z)
      (v z) (room z) (full (C z k) (L z)) (probes.independent z) (limit z) (reads z k hk) (eligible z k hk)

variable {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem flex_of_tests (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z + 1)) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (eligible : Eligible p) (reads : ∀ z k, 1 ≤ k → ∀ t, Public.Reads (accesses (use z k)) (A z t))
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (tiny : UniformSmall (magnitude (charge C use p size hh K e (fun z ↦ Derived.transform (enc z) (decode z)) S A)))
    (tests : Flex.Small (Compile.Selected.flexPlans C use size hh enc fill pad A) (Plain.inputs m q h S bits))
    (probes : Flex.Small (Compile.Selected.flexProbes C use p size hh enc fill pad A) (Plain.inputs m q h S bits)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  have eq : Close (flexTotal hh K e S A enc decode) (part C use size hh K e (fun z ↦ Derived.transform (enc z) (decode z)) S A) := by
    refine Common.scale pq ph pl (small_add tests.keys tests.cipher) ?_
    intro z k hk
    exact flex_signed (sample (C z k) (size z)) k (use z k) (fill z) (pad z) (v z)
      (room z) (full (C z k) (L z)) (tests.independent z) (parse z) (limit z) (reads z k hk) (uniformKey z)
  refine ⟨eq.transfer ?_, Derived.reliable_of_queries v pm pq ph fixed small limit
    (fun z ↦ (room z).le)⟩
  refine Mass.controlled (d := delta C use p size hh K e (fun z ↦ Derived.transform (enc z) (decode z)) S A)
    pq ph pl (small_add probes.keys probes.cipher) tiny ?_ ?_
  · intro z k hk
    exact transfer (sample (C z k) (size z)) k (use z k) (p z k)
      _ _ _ _ _ _ (full (C z k) (L z)) (eligible z k hk)
  · intro z k hk
    exact flex_monitored (sample (C z k) (size z)) k (use z k) (p z k) (fill z) (pad z)
      (v z) (room z) (full (C z k) (L z)) (probes.independent z) (parse z) (limit z) (reads z k hk) (uniformKey z) (eligible z k hk)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample
