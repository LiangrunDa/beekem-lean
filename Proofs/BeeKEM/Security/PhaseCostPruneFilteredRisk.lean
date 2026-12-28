module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredPeel

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Risk

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

abbrev Condition (m : Nat → Nat) := ∀ z : Nat, Nat → Trace (m z) → Prop

variable {P : Nat → Suite} {bits m q N B W h : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (E : Condition m)

def Scope : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ u, ∀ v ∈ pool (q z) k (Joint.outputs J hh K e f A z k u), E z k v

noncomputable def misses : Amount :=
  fun z k ↦ mean fun u : Seeds bits q N z ↦
    (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
      {ω | ¬ Eligible (q z) k {v | E z k v} (Joint.outputs J hh K e f A z k u ω)}

def Rare : Prop :=
  UniformSmall (magnitude (Cap.amount q (misses J hh K e S f A E)))

variable {J hh K e S f A E} {G : Condition m}

theorem Scope.rare (ok : Scope J hh K e f A E) : Rare J hh K e S f A E := by
  apply (Cap.rare_iff ..).mpr
  refine ⟨_,Negligible.zero,fun z k hk high ↦ ?_⟩
  have nil (u) : {ω | ¬ Eligible (q z) k {v | E z k v} (Joint.outputs J hh K e f A z k u ω)} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    exact fun ω miss ↦ miss (fun b win yes ↦ ok z k hk high u _ ⟨⟨win,ω,b,rfl⟩,yes⟩)
  simp only [magnitude,misses,nil,measureReal_empty,mean_const ((J z).nonempty (bits z))]
  simp

theorem nonneg (z k : Nat) : 0 ≤ misses J hh K e S f A E z k := by
  unfold misses mean
  positivity

theorem Rare.mono (ok : Rare J hh K e S f A E)
    (imp : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ v, possible (q z) k v = true → E z k v → G z k v) :
    Rare J hh K e S f A G := by
  obtain ⟨ε,small,le⟩ := (Cap.rare_iff ..).mp ok
  apply (Cap.rare_iff ..).mpr
  refine ⟨ε,small,fun z k hk high ↦ le_trans ?_ (le z k hk high)⟩
  unfold magnitude
  apply ENNReal.ofReal_le_ofReal
  rw [abs_of_nonneg (nonneg z k),abs_of_nonneg (nonneg z k)]
  apply Common.Sample.mean_le
  intro u
  refine measureReal_mono ?_
  exact fun ω miss hit ↦ miss (fun b win yes ↦ imp z k hk high _ yes (hit b win yes))

variable {F : Fields bits m q N W} {C : Peel.Actions bits m q N}

def Handles (q : Nat → Nat) (E : Condition m) (F : Fields bits m q N W)
    (C : Peel.Actions bits m q N) (B : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ u, Peel.Good (F z k u) k (B z)
    {v | possible (q z) k v = true ∧ E z k v} (C z k u)

theorem Handles.supported (ok : Handles q E F C B) :
    Rounds.Supported J hh K e S f A F C B (misses J hh K e S f A E) := by
  intro z k hk high
  refine ⟨_,fun u ↦ ⟨_,ok z k hk high u,?_⟩,le_rfl⟩
  refine measureReal_mono ?_
  exact fun ω miss hit ↦ miss fun b win yes ↦ ⟨yes,hit b win yes⟩

theorem Handles.adequate (V : Peel.Meter.Software F C) (pos : ∀ z, 0 < B z)
    (pm : PolyBound m) (pq : PolyBound q) (pB : PolyBound B) (pW : PolyBound W)
    (fast : Peel.Meter.Fast V) (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (ok : Handles q E F C B) (rare : Rare J hh K e S f A E) :
    Adequate (Rounds.base V pos pm pq pB pW fast) J hh K e S f A :=
  fun d ↦ ⟨(),_,rare,(ok.supported (J := J) (S := S) (A := A)).attains lim pos d⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Risk
