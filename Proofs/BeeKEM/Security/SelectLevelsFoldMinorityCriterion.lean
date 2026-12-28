module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMinorityLabels

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

namespace Reach

open Registration Concentration
open Attention (Law mass mass_mono Compares)

open Finset Opposing

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}

noncomputable def disputed (W : Law m) (d : Target.Selectors m q) (z k : Nat)
    (x : Transcript (User (m z)) → Prop) {n : Nat} (D : Encoder (m z) (q z) n) :=
  mixed (W z k) x (D.invert (Varying.positive q z) k (d z).2.2.1)
    (D.keep (Varying.positive q z) k (d z).2.2.1)

def Simple (W : Law m) (d : Target.Selectors m q) (b z k : Nat)
    (x : Transcript (User (m z)) → Prop) :=
  ∃ (n u : Nat) (D : Encoder (m z) (q z) n), D.Within u ∧
    Encoder.fee (m z) (q z) n u ≤ budget q b z ∧
    (∀ t, x t → D.consistent (Varying.positive q z) k (d z).2.2.1 t) ∧
    2^((disputed W d z k x D).card+1) ≤ z^b

def FewConflicts (W : Law m) (d : Target.Selectors m q) :=
  ∀ a : Nat, ∃ b l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∀ x : Transcript (User (m z)) → Prop, (∀ t, x t → event d z k t) →
      1 < (z:ℝ≥0∞)^a * (W z k).value x →
        ∃ y, (∀ t, y t → x t) ∧ 1 < (z:ℝ≥0∞)^b * (W z k).value y ∧ Simple W d b z k y

theorem Simple.success {z k b : Nat} {x : Transcript (User (m z)) → Prop}
    (yes : Simple W d b z k x) (sub : ∀ t, x t → event d z k t)
    (one : 1 ≤ z) (large : 1 < (z:ℝ≥0∞)^b * (W z k).value x) :
    ∃ c : Pool m q (b+b) z, 1 < (z:ℝ≥0∞)^(b+b) *
      (W z k).value (fun t ↦ x t ∧ serves d z k c.val t) := by
  obtain ⟨n,u,D,cheap,fee,clear,small⟩ := yes
  let i := (d z).2.2.1
  let A := D.invert (Varying.positive q z) k i
  let B := D.keep (Varying.positive q z) k i
  obtain ⟨T,low⟩ := recover (W z k) x A B clear
  have le : budget q b z ≤ budget q (b+b) z :=
    Nat.add_le_add_left (Nat.pow_le_pow_right one (Nat.le_add_right _ _)) _
  let c : Entry (m z) (q z) := ⟨D.policy i T,D.reader i T⟩
  refine ⟨⟨c,fun t l v ↦ (D.steps i T cheap t l v).trans (fee.trans le)⟩,?_⟩
  rw [pow_add,mul_assoc]
  refine large.trans_le (mul_le_mul_right (low.trans ?_) _)
  have pay : (2:ℝ≥0∞)^((disputed W d z k x D).card+1) ≤ (z:ℝ≥0∞)^b :=
    by exact_mod_cast small
  refine (mul_le_mul_left pay _).trans (mul_le_mul_right ((W z k).mono ?_) _)
  rintro t h
  obtain ⟨_,_,run,_,hit⟩ := sub t h.1
  exact ⟨h.1,(D.covered_iff _ _ _ T t run hit).mpr h.2⟩

theorem FewConflicts.local_of (ok : FewConflicts W d) : Local W d := by
  intro a
  obtain ⟨b,l,all⟩ := ok a
  refine ⟨b+b,max l 1,fun z hz k pos le x sub big ↦ ?_⟩
  rw [Nat.cast_pow] at big
  obtain ⟨y,incl,large,few⟩ := all z (by omega) k pos le x sub big
  obtain ⟨c,high⟩ := few.success (fun t h ↦ sub t (incl t h)) (by omega) large
  refine ⟨c,?_⟩
  rw [Nat.cast_pow]
  exact high.trans_le (mul_le_mul_right ((W z k).mono fun t h ↦ ⟨incl t h.1,h.2⟩) _)

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
