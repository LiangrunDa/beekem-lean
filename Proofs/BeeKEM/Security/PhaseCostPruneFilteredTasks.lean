module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredScope
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Tasks

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

abbrev Task (bits m q N : Nat → Nat) :=
  ∀ z : Nat, Nat → Seeds bits q N z → Set (Trace (m z)) → Prop

variable {P : Nat → Suite} {bits m q N B W h : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (T : Task bits m q N)

def Supported (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ b : Seeds bits q N z → ℝ,
    (∀ u, ∃ xs, T z k u xs ∧
      (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
        {ω | ¬ Eligible (q z) k xs (Joint.outputs J hh K e f A z k u ω)} ≤ b u) ∧
    mean b ≤ err z k

def Full : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ u, T z k u (pool (q z) k (Joint.outputs J hh K e f A z k u))

variable {J hh K e S f A T} {err : Amount}

theorem Full.supported (ok : Full J hh K e f A T) :
    Supported J hh K e S f A T (fun _ _ ↦ 0) := by
  intro z k hk upper
  refine ⟨fun _ ↦ 0,?_,?_⟩
  · intro u
    let Y := Joint.outputs J hh K e f A z k u
    refine ⟨_,ok z k hk upper u,?_⟩
    have nil : {ω | ¬ Eligible (q z) k (pool (q z) k Y) (Y ω)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω miss ↦ miss
        (fun b win yes ↦ ⟨Joint.contains_pair k Y ω b win,yes⟩)
    exact le_of_eq ((congrArg (Measure.real _) nil).trans measureReal_empty)
  rw [mean_const ((J z).nonempty (bits z))]

theorem Supported.attains {C : Plans bits m q N B W} {d : Nat}
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (ok : Supported J hh K e S f A T err)
    (build : ∀ z k u xs, T z (cap (q z+1) k) u xs →
      Ready (C z k u) k (trials m q (fun j ↦ B j+1) W d z)
        {v | Eligible (q z) k (Cap.short (q z+1) xs) v}) :
    Attains J hh K e S f A C d (Cap.amount q err) := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z (cap (q z+1) k) (cap_pos _ hk) (cap_le _ _)
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨xs,good,rare⟩ := each u
  refine ⟨_,build z k u xs good,?_⟩
  change (law _ _).real {ω | ¬ Eligible (q z) k (Cap.short (q z+1) xs)
    (Joint.outputs J hh K e f A z k u ω)} ≤ b u
  simp only [eligible_iff (Cap.outputs_length lim J hh K e f z (cap (q z+1) k) u _),
    Cap.outputs_eq lim J hh K e f z k u]
  exact rare

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Tasks
