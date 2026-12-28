module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProbability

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

def tries (d : Nat → Nat) (z : Nat) := d z * (z+1)

theorem tries_poly (pd : PolyBound d) : PolyBound (tries d) :=
  pd.mul ((show PolyBound (fun z ↦ z) from ⟨1,0,by simp⟩).add (PolyBound.const 1))

theorem tries_pos (hd : ∀ z, 0 < d z) (z : Nat) : 0 < tries d z :=
  Nat.mul_pos (hd z) (Nat.succ_pos z)

abbrev budget (s d : Nat → Nat) := bitsFor s (tries d)

theorem budget_poly (ps : PolyBound s) (pd : PolyBound d) : PolyBound (budget s d) :=
  ps.mul (tries_poly d pd)

variable (hd : ∀ z, 0 < d z)

def plan := G.book (tries d) (tries_pos d hd)

def Rich : Prop := ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (count r z), ∀ ω,
  Lottery.Retry.Dense (d z) (G.probe z j a
    (Last.front a (Joint.run a (protocol S hh m q z) (f z) (X j.val z) ω false)))

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def sparse (z k : Nat) (j : Fin (count r z)) : ℝ :=
  let a := clipped q z k
  (law (Wide.draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real
    {ω | ¬ Lottery.Retry.Dense (d z) (G.probe z j a
      (Last.front a (Joint.run a (protocol S hh m q z) (f z) (X j.val z) ω false)))}

def Often := UniformSmall (magnitude fun z k ↦ mean (G.sparse d hh S f X z k))

def RawOften := G.Often d hh S (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q A j z)

def FlexOften :=
  G.Often d hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T)

theorem often (ok : G.Rich d hh S f X) : G.Often d hh S f X := by
  refine ⟨_,Negligible.zero,fun z k hk ↦ ?_⟩
  have small (j : Fin (count r z)) : G.sparse d hh S f X z k j = 0 := by
    have each := ok z _ (cap_pos (q z+1) hk) (cap_le _ _) j
    simp [sparse,clipped,each]
  simp [magnitude,show G.sparse d hh S f X z k = fun _ ↦ 0 from funext small,mean_const (Private.positive r z)]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (agree : ∀ z (j : Fin (count r z)) (v : Fin (count (budget s d) z)),
  Y (Extra.join r (budget s d) z (j,v)).val z = X j.val z)

include agree

theorem conditional (z k : Nat) (j : Fin (count r z)) :
    mean (fun v : Fin (count (budget s d) z) ↦
      (G.plan d hd).uncovered hh S f Y (Extra.join r (budget s d) z (j,v)).val z k) ≤
    G.sparse d hh S f X z k j + 1/(2:ℝ)^(z+1) := by
  let a := clipped q z k
  let μ := law (Wide.draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))
  let p := fun ω ↦ G.probe z j a
    (Last.front a (Joint.run a (protocol S hh m q z) (f z) (X j.val z) ω false))
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have le := amplify μ (Private.positive s z) (hd z) p (z+1)
    (fun R ↦ observation a (protocol S hh m q z) (f z) (X j.val z) false
      (fun t ↦ R (G.probe z j a (Last.front a t))))
  refine le_trans (le_of_eq (Eq.trans ?_ (mean_equiv (code s (tries d) z) _))) le
  apply congrArg mean
  funext v
  simp only [Book.uncovered, Cap.amount, plan, agree]
  apply congrArg μ.real
  ext ω
  simp only [Set.mem_ofPred_eq, pass_iff, not_exists, ← Bool.not_eq_true, p, probe_iff]
  rfl

theorem average_le (z k : Nat) :
    Randomize.avg (count (Extra.width r (budget s d))) ((G.plan d hd).uncovered hh S f Y) z k ≤
      mean (G.sparse d hh S f X z k) + 1/(2:ℝ)^(z+1) := by
  unfold Randomize.avg
  rw [Extra.split]
  refine (Common.Sample.mean_le (fun j ↦
    G.conditional d hh S f X Y hd agree z k j)).trans ?_
  rw [Common.Sample.mean_add, mean_const (Private.positive r z)]

theorem mostly (few : G.Often d hh S f X) :
    (G.plan d hd).Mostly hh S f (Extra.width r (budget s d)) Y := by
  have e : UniformSmall (fun z _ ↦ ENNReal.ofReal (1/(2:ℝ)^(z+1))) :=
    ⟨_,Lottery.Retry.exponential,fun _ _ _ ↦ le_rfl⟩
  unfold Often at few
  apply (few.add e).mono
  intro z k _
  have zero : 0 ≤ Randomize.avg (count (Extra.width r (budget s d)))
      ((G.plan d hd).uncovered hh S f Y) z k :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)
  rw [magnitude,abs_of_nonneg zero]
  exact (ENNReal.ofReal_le_ofReal
    ((G.average_le d hh S f X Y hd agree z k).trans (add_le_add_left (le_abs_self _) _))).trans
      ENNReal.ofReal_add_le

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
