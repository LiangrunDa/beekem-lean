module

public import Proofs.BeeKEM.Security.PhasePrivateBinaryPlan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Binary

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}

open scoped ENNReal
open Residual (Amount Lower deficit magnitude)
open Window (UpTo Book RawReady FlexReady)
open Lottery.Retry (mean mean_const)
variable {L W s : Nat → Nat}

open Training.Panel
open HeldOut (Trace)
open Filtered.VCD (budget dominates)

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (X : Nat → Derived.Actors P bits m q) (b : Bool)

def side {m : Nat} (b : Bool) (k : Nat) (t : Trace m) :=
  select (answer b (Window.Last.front k t))

theorem selected {m : Nat} (b : Bool) (k : Nat) (t : Trace m) :
    (answer b (Window.Last.front k t)).guess = true ↔
      if b then Game.Accept k true t else ¬Game.Accept k true t := by
  have eq := Cost.check_iff t.dag k t.log
  cases b <;> cases e : (Cost.check t.dag k t.log).value <;>
    simp [answer,Window.Last.front,Game.Accept,← eq,e]

theorem kept {m : Nat} (b : Bool) (k : Nat) (t : Trace m)
    (ok : if b then Game.Accept k true t else ¬Game.Accept k true t) :
    side b k t = answer b (Window.Last.front k t) := ite_eq_left ((selected b k t).mpr ok)

theorem erased {m : Nat} (b : Bool) (k : Nat) (t : Trace m)
    (no : ¬(if b then Game.Accept k true t else ¬Game.Accept k true t)) :
    side b k t = Training.Paired.silent m := ite_eq_right ((selected b k t).not.mpr no)

def observe (z k j : Nat) :=
  side b k ∘ Contact.record (protocol S hh m q z) (f z) (X j z) k

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def tailRisk (i d : Nat) : Amount :=
  Randomize.avg (count r) fun j ↦ Cap.amount q fun z k ↦
    Diagonal.chance (Contact.draw (S.S z) (bits z) (m z) (q z) (h z))
      (observe hh S f X b z k j) (q z) k (Filtered.VCD.budget i z) (Diagonal.length m q i d z)

noncomputable def statistic (t : Nat → Nat) : Amount :=
  Randomize.avg (count r) fun j ↦ Cap.amount q fun z k ↦
    First.expected (Contact.draw (S.S z) (bits z) (m z) (q z) (h z))
      (observe hh S f X b z k j) (q z) k (t z)

def Scores : Prop := ∀ d, ∃ i, Accuracy (d+2) (magnitude (tailRisk hh S f r X b i d))

def Scaled : Prop :=
  ∀ d, ∃ i l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k →
    (z:ℝ)^(d+2) * (2 * statistic hh S f r X b (Diagonal.length m q i d) z k) ≤ Filtered.VCD.budget i z

def Sublinear : Prop :=
  ∃ (a : Nat) (p : Nat → Nat), PolyBound p ∧ ∀ t, PolyBound t →
    ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k →
      (statistic hh S f r X b t z k)^(a+1) ≤ (p z:ℝ)*(t z:ℝ)^a

variable (Y : Training.Panel.Players P bits m q)
    (run : ∀ a j z, Y a j z = dual b a (X j z))

include run

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem read_eq (z a j : Nat) : read hh S f Y z a j = observe hh S f X b z a j := by
  funext v
  rw [read,Contact.reader,run]
  exact congrArg select (paired b a (protocol S hh m q z) (f z) (X j z) a
    (v.1,cat v.2 (fun _ _ ↦ false)) false)

theorem miss_eq (i d : Nat) : miss hh S f r Y i d = tailRisk hh S f r X b i d := by
  funext z k
  simp only [miss,Randomize.avg,failure,tailRisk,read_eq hh S f X b Y run]

theorem scores_iff : Scores hh S f r X b ↔ Adequate hh S f r Y := by
  simp only [Scores,Adequate,miss_eq hh S f r X b Y run]

omit run

variable {hh S f r X b}

theorem Sublinear.scaled (pm : PolyBound m) (pq : PolyBound q)
    (ok : Sublinear hh S f r X b) : Scaled hh S f r X b := by
  obtain ⟨a,p,pp,small⟩ := ok
  intro d
  obtain ⟨i,large⟩ := dominates (Diagonal.payment_poly pm pq pp a d)
  obtain ⟨l,up⟩ := Diagonal.length_ratio pm pq i d
  obtain ⟨u,low⟩ := small _ (Diagonal.length_poly pm pq i d)
  refine ⟨i,max l u,fun z hz k hk ↦ ?_⟩
  obtain ⟨lo,hi⟩ := max_le_iff.mp hz
  exact Diagonal.absorb (low z hi k hk) (up z lo) (large z)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem markov (i d z k : Nat) :
    Filtered.VCD.budget i z * tailRisk hh S f r X b i d z k ≤
      2 * statistic hh S f r X b (Diagonal.length m q i d) z k := by
  unfold tailRisk statistic Randomize.avg
  rw [← mean_scale,← mean_scale]
  apply Common.Sample.mean_le
  intro j
  let a := cap (q z+1) k
  exact Diagonal.markov (Contact.draw (S.S z) (bits z) (m z) (q z) (h z))
    (observe hh S f X b z a j.val) (q z) a _ _

theorem Scaled.scores (ok : Scaled hh S f r X b) : Scores hh S f r X b := by
  intro d
  obtain ⟨i,l,small⟩ := ok d
  refine ⟨i,l,fun z hz k hk ↦ ?_⟩
  have nn : 0 ≤ tailRisk hh S f r X b i d z k :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)
  rw [magnitude,abs_of_nonneg nn,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_one]
  have pos : 0 < Filtered.VCD.budget i z := by unfold Filtered.VCD.budget; positivity
  apply le_of_mul_le_mul_left _ (show 0 < (Filtered.VCD.budget i z:ℝ) from by exact_mod_cast pos)
  rw [mul_one,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (markov i d z k) (by positivity)).trans (small z hz k hk)

theorem Sublinear.scores (pm : PolyBound m) (pq : PolyBound q)
    (ok : Sublinear hh S f r X b) : Scores hh S f r X b := (ok.scaled pm pq).scores

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary
