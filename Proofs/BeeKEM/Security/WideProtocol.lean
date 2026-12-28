module

public import Proofs.BeeKEM.Security.WideLinearFamily
public import Proofs.BeeKEM.Security.WideCorrectBudget
public import Proofs.BeeKEM.Security.Concurrent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

open _root_.Proofs.BeeKEM.Security.Wave

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable (m q h : Nat → Nat) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)

theorem reliable_of_queries {ε : Nat → ℝ≥0∞} {A : Actors P bits m}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (queries : ∀ z, Game.QueryBound (A z) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) ≤ h z) :
    Reliable m q h hh K e S A := by
  have p := ((pq.add (PolyBound.const 1)).mul ph).mul (sizes_poly pm pq ph)
  exact ⟨_, small.mul_poly p, fun z k _ w ↦
    failure_of_queries (hh z) (v z) (e z) (fixed z) (queries z) (room z) k w⟩

variable (M : Nat)

noncomputable def protocol :=
  Concurrent.protocol (fun z ↦ generate M (q z) (h z) (hh z) (K z) (e z))
    (fun z ↦ draws (S z) M (q z) (h z))

variable {q h hh K e S M} {ε : Nat → ℝ≥0∞} {A : Players (User M) P bits}

theorem Reliable.correct (rel : Reliable (fun _ ↦ M) q h hh K e S A) :
    let D := protocol q h hh K e S M
    (D.runs A).Correct D.experiment.law := by
  obtain ⟨f, small, bound⟩ := rel
  refine ⟨inferInstance, (protocol q h hh K e S M).observable_runs A, f, small, ?_⟩
  intro z k hk b
  exact le_trans (measure_mono (fun _ bad ↦ Or.inl bad)) (bound z k hk (fun _ ↦ b))

theorem protocol_of_tests {fill : ∀ z, (P z).SK}
    (v : Dual.Consistent K S) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (queries : ∀ z, Game.QueryBound (A z) (q z + 1))
    (scope : Scope (fun _ ↦ M) q h hh K e S A)
    (tests : Linear.Small (rowPlans (fun _ ↦ M) q h hh e fill A)
      (rootPlans (fun _ ↦ M) q h hh e fill A) (inputs (fun _ ↦ M) q h S bits)) :
    let D := protocol q h hh K e S M
    D.experiment.Indistinguishable A ∧ (D.runs A).Correct D.experiment.law := by
  have both := linear_of_tests v (PolyBound.const M) pq ph fixed small queries scope tests
  exact ⟨⟨(protocol q h hh K e S M).observable A, both.1⟩, both.2.correct⟩

theorem protocol_secure {efficient : Players (User M) P bits → Prop}
    (v : Dual.Consistent K S) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (reduce : ∀ A, efficient A → (∀ z, Game.QueryBound (A z) (q z + 1)) ∧
      Scope (fun _ ↦ M) q h hh K e S A ∧ ∃ fill,
      Linear.Small (rowPlans (fun _ ↦ M) q h hh e fill A)
      (rootPlans (fun _ ↦ M) q h hh e fill A) (inputs (fun _ ↦ M) q h S bits)) :
    let D := protocol q h hh K e S M
    D.experiment.Secure efficient ∧
      ∀ A, efficient A → (D.runs A).Correct D.experiment.law := by
  have both (a) (ok : efficient a) :
      let D := protocol q h hh K e S M
      D.experiment.Indistinguishable a ∧ (D.runs a).Correct D.experiment.law := by
    obtain ⟨queries, scope, _, tests⟩ := reduce a ok
    exact protocol_of_tests v pq ph fixed small queries scope tests
  exact ⟨fun a ha ↦ (both a ha).1, fun a ha ↦ (both a ha).2⟩

end Proofs.BeeKEM.Security.Live.Wide
