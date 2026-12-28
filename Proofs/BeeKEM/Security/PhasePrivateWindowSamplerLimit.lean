module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBookLimit
public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerMain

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

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Sampler

variable (G : Sampler m q r s L W) (d : Nat → Nat)
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X Y : Nat → Derived.Actors P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

variable (hd : ∀ z, 0 < d z)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def lack : Amount :=
  fun z k ↦ mean (G.sparse d hh S f X z k)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (agree : ∀ z (j : Fin (count r z)) (v : Fin (count (budget s d) z)),
  Y (Extra.join r (budget s d) z (j,v)).val z = X j.val z)

include agree

theorem up :
    UpTo (magnitude (Randomize.avg (count (Extra.width r (budget s d)))
      ((G.plan d hd).uncovered hh S f Y))) (magnitude (G.lack d hh S f X)) := by
  refine ⟨fun z _ ↦ ENNReal.ofReal (1/(2:ℝ)^(z+1)),
    ⟨_,Lottery.Retry.exponential,fun _ _ _ ↦ le_rfl⟩,fun z k _ ↦ ?_⟩
  have zero : 0 ≤ Randomize.avg (count (Extra.width r (budget s d)))
      ((G.plan d hd).uncovered hh S f Y) z k :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)
  rw [magnitude,abs_of_nonneg zero]
  exact (ENNReal.ofReal_le_ofReal
    ((G.average_le d hh S f X Y hd agree z k).trans (add_le_add_left (le_abs_self _) _))).trans
      ENNReal.ofReal_add_le

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
