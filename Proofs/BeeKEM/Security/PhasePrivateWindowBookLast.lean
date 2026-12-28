module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBookIff

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r L W : Nat → Nat} {σ : Nat → Type}

open Pack (Feature Online)
open Pack.Meter (Slicer)
open Pack.Keyed.Meter (Routine)
open Prune.Meter (onlineCost)
open Cost (Tick)
open RandomBits (clipped)
open Filtered.Direct (cuts schedule)

namespace Book

variable (H : Book m q L W) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (Y : Training.Panel.Players P bits m q)
    (X : Nat → Derived.Actors P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Residual (Amount magnitude)
open Lottery.Retry (mean mean_const)
open scoped ENNReal

def Covers : Prop :=
  ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ (j : Fin (count r z)) ω,
    H.Pass j.val z a (Last.front a (Joint.run a (protocol S hh m q z)
      (f z) (X j.val z) ω false))

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def uncovered (j : Nat) : Amount :=
  Cap.amount q fun z a ↦
    (law (Wide.draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real
      {ω | ¬ H.Pass j z a (Last.front a (Joint.run a (protocol S hh m q z)
        (f z) (X j z) ω false))}

def Mostly := UniformSmall (magnitude (Randomize.avg (count r) (H.uncovered hh S f X)))

def RawMostly := H.Mostly hh S (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q A j z)

def FlexMostly :=
  H.Mostly hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)

theorem fold_last (lim : ∀ a j z u, Game.QueryBound (Y a j z u) (q z+1))
    (run : ∀ a j z, Y a j z = Last.restrictPlayer a (X j z)) :
    H.missed hh S f r Y = Randomize.avg (count r) (H.uncovered hh S f X) := by
  rw [H.missed_eq hh S f r Y lim]
  unfold lack uncovered
  simp only [run,Last.single]

variable {H hh S f r X}

theorem Covers.mostly (ok : H.Covers hh S f r X) : H.Mostly hh S f r X := by
  refine ⟨_,Negligible.zero,fun z k hk ↦ ?_⟩
  have all (j : Fin (count r z)) : uncovered H hh S f X j.val z k = 0 := by
    unfold uncovered Cap.amount
    have yes := ok z _ (cap_pos (q z+1) hk) (cap_le _ _) j
    simp [yes]
  simp [magnitude,Randomize.avg,all,mean_const (Private.positive r z)]

theorem Rare.mostly (ok : H.Rare hh S f r X) : H.Mostly hh S f r X := by
  apply UniformSmall.mono ok
  intro z k _
  apply ENNReal.ofReal_le_ofReal
  have nonneg : 0 ≤ Randomize.avg (count r) (H.uncovered hh S f X) z k :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)
  rw [abs_of_nonneg nonneg]
  refine le_trans ?_ (le_abs_self _)
  apply Common.Sample.mean_le
  intro j
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω no fit
  apply no
  apply register _ fit
  rw [← Last.single]
  exact Replayed.derived _ _ _ _ _ _ _

end Book

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
