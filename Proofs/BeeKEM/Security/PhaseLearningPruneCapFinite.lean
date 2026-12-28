module

public import Proofs.BeeKEM.Security.PhaseLearningPruneCapSupport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Cap

open IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Keyed (Policy)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

open MeasureTheory
open Residual (Amount magnitude)
open Lottery.Retry (mean)

theorem within {Q k : Nat} (hk : k ≤ Q+1) : cap Q k = k := min_eq_left hk

theorem rare_iff (q : Nat → Nat) (err : Amount) :
    UniformSmall (magnitude (amount q err)) ↔
      ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 → magnitude err z k ≤ ε z := by
  constructor
  · rintro ⟨ε,small,bound⟩
    refine ⟨ε,small,fun z k hk upper ↦ ?_⟩
    have price := bound z k hk
    simpa only [magnitude,amount,within (Q := q z+1) upper] using price
  rintro ⟨ε,small,bound⟩
  exact ⟨ε,small,fun z k hk ↦ bound z _ (cap_pos _ hk) (cap_le (q z+1) k)⟩

variable {P : Nat → Suite} {bits m q N W h B : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {F : Fields bits m q N W} {err : Amount}

def FiniteFull (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (F : Fields bits m q N W) (B : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ u, Feasible (F z k u) k (B z)
    (Joint.scored k (Joint.outputs J hh K e f A z k u))

variable (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))

include lim in
theorem full_iff :
    Full J hh K e f A (fields F) B ↔ FiniteFull J hh K e f A F B := by
  constructor
  · intro all z k hk upper u
    simpa only [fields,within (Q := q z+1) upper] using all z k hk u
  intro ok z k hk u
  rw [scored_eq _ k (outputs_length lim J hh K e f z k u), outputs_eq lim J hh K e f z k u]
  exact feasible (ok z _ (cap_pos _ hk) (cap_le (q z+1) k) u)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

def FiniteSupported (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (F : Fields bits m q N W) (B : Nat → Nat) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ b : Seeds bits q N z → ℝ,
    (∀ u, ∃ pool : Set (Trace (m z)), Feasible (F z k u) k (B z) pool ∧
      (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
        {ω | ¬ Joint.Eligible k pool (Joint.outputs J hh K e f A z k u ω)} ≤ b u) ∧
    mean b ≤ err z k

include lim in
theorem supported_iff :
    Supported J hh K e S f A (fields F) B (amount q err) ↔
      FiniteSupported J hh K e S f A F B err := by
  constructor
  · intro all z k hk upper
    simpa only [fields,amount,within (Q := q z+1) upper] using all z k hk
  intro ok z k hk
  obtain ⟨b,each,price⟩ := ok z _ (cap_pos _ hk) (cap_le (q z+1) k)
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,possible,miss⟩ := each u
  refine ⟨_,feasible possible,?_⟩
  simp only [outputs_eq lim J hh K e f z k u,
    eligible_iff (outputs_length lim J hh K e f z (cap (q z+1) k) u _)]
  exact miss

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Cap
