module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBookRisk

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
    (r : Nat → Nat) (X : Nat → Derived.Actors P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Residual (Amount magnitude)
open Lottery.Retry (mean mean_const)
open scoped ENNReal

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {H hh S f r X}

theorem All.rare (ok : H.All hh S f r X) : H.Rare hh S f r X := by
  refine ⟨_,Negligible.zero,fun z k hk ↦ ?_⟩
  have all (j : Fin (count r z)) : rejection H hh S f X j.val z k = 0 := by
    unfold rejection Cap.amount
    have yes := ok z _ (cap_pos (q z+1) hk) (cap_le _ _) j
    simp [yes]
  simp [magnitude,Randomize.avg,all,mean_const (Private.positive r z)]

variable (H hh S f r) (Y : Training.Panel.Players P bits m q)

noncomputable def missed : Amount :=
  Randomize.avg (count r) fun j z k ↦
    ByKey.averageMiss (cuts q) (ByKey.lift (H.choices P bits h j))
      hh S.K S.e S.S f (Y (clipped q z k) j) z k

theorem missed_nonneg (z k : Nat) : 0 ≤ H.missed hh S f r Y z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ ByKey.averageMiss_nonneg ..) (Nat.cast_nonneg _)

theorem missed_le (lim : ∀ a j z u, Game.QueryBound (Y a j z u) (q z+1))
    (run : ∀ a j z, Y a j z = Last.restrictPlayer a (X j z)) (z k : Nat) :
    H.missed hh S f r Y z k ≤ Randomize.avg (count r) (H.rejection hh S f X) z k := by
  apply Common.Sample.mean_le
  intro j
  let a := clipped q z k
  let G := protocol S hh m q z
  refine (Common.Sample.mean_le (g := fun _ ↦ H.rejection hh S f X j.val z k) ?_).trans
    (mean_const ((cuts q z).nonempty (bits z)) _).le
  intro u
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω no hit
  apply no
  apply Filtered.VCD.Input.Ideal.admits k G (f z) (Y a j.val z) (lim _ _ _) (cuts q z) u
    (H.positive z) (H.field j.val z a) (H.rows j.val z a) ω
  rw [run]
  dsimp only [a,clipped]
  rw [Last.single]
  exact hit

theorem low (lim : ∀ a j z u, Game.QueryBound (Y a j z u) (q z+1))
    (run : ∀ a j z, Y a j z = Last.restrictPlayer a (X j z))
    (rare : H.Rare hh S f r X) :
    UniformSmall (magnitude (H.missed hh S f r Y)) := by
  apply UniformSmall.mono rare
  intro z k _
  rw [magnitude,abs_of_nonneg (H.missed_nonneg hh S f r Y z k)]
  exact ENNReal.ofReal_le_ofReal ((H.missed_le hh S f r Y lim run z k).trans (le_abs_self _))

end Book

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
