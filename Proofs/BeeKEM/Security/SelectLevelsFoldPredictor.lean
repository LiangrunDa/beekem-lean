module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFeatureBound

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

structure Predictor (m q : Nat → Nat) where
  entry : ∀ z, Nat → Policy (m z) (q z)
  read : ∀ z k, Reader (entry z k)
  fee : ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → (read z k).Within (p z)

namespace Predictor

variable (Y : Predictor m q) (pm : PolyBound m) (pq : PolyBound q)
    (d : Target.Selectors m q) (r a : Nat)

def alphabet (m q : Nat → Nat) := fun z ↦ m z+1+q z

def features : Features m q (alphabet m q) where
  poly := (pm.add (PolyBound.const 1)).add pq
  code z k := Policy.separate (Y.read z k)
  fee := by
    obtain ⟨u,pu,fast⟩ := Y.fee
    exact ⟨_,Policy.sep_poly pm pq pu,fun z k pos ↦ Policy.separate_steps _ (fast z k pos)⟩

def fits (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t →
    Cuts.Full (Varying.positive q z) k (d z).2.2.1 t ∧
    (Y.entry z k).cost (Varying.positive q z) k (d z).2.2.1 t ≤ L z

def close : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  let n := Cuts.total (Varying.positive q z) k i t
  let e := (Y.entry z k).misses (Varying.positive q z) k i t
  Screen.Accept k i.val t →
    Cuts.Full (Varying.positive q z) k i t ∧
    (min e (n-e) ≤ r ∨ Cuts.Size.weight e (n-e) ≤ Nat.log 2 (z^a+1))

theorem fits_iff (L : Nat → Nat) :
    RealIff q (Y.fits d L) ((Y.features pm pq).fits d L) := by
  intro z k _ _ t run
  unfold fits Features.fits
  apply forall_congr'
  intro hit
  have eq := Policy.sep_consistent (Y.read z k) run hit
  constructor
  · rintro ⟨ok,low⟩
    exact ⟨eq.mpr ok,(Policy.serial_cost _ _ _ _ (Y.read z k) run hit ok).le.trans low⟩
  rintro ⟨good,low⟩
  have ok := eq.mp good
  exact ⟨ok,(Policy.serial_cost _ _ _ _ (Y.read z k) run hit ok).ge.trans low⟩

theorem close_iff :
    RealIff q (Y.close d r a) ((Y.features pm pq).small d r a) := by
  intro z k _ _ t run
  simp only [close,Features.small,features]
  apply forall_congr'
  intro hit
  have eq := Policy.sep_consistent (Y.read z k) run hit
  constructor
  · rintro ⟨ok,small⟩
    exact (Policy.serial_small _ _ _ _ _ run hit ok).mpr small
  intro small
  have ok := eq.mp small.1
  exact ⟨ok,(Policy.serial_small _ _ _ _ _ run hit ok).mp small⟩

theorem correct : RealSub q (Y.close d r a)
    ((Y.features pm pq).fits d (Folded.Threshold.cost (alphabet m q) r a)) :=
  fun z k pos le t run yes ↦ (Y.features pm pq).small_sub d r a z k pos le t run
    ((Y.close_iff pm pq d r a z k pos le t run).mp yes)

noncomputable def flex (S : Setup P bits) (T : FlexCase P bits m q) :=
  (Y.features pm pq).flex pm pq (Folded.Threshold.poly (Y.features pm pq).poly r a) S T

noncomputable def raw (S : Setup P bits) (A : RawCase P bits m q) :=
  (Y.features pm pq).raw pm pq (Folded.Threshold.poly (Y.features pm pq).poly r a) S A

noncomputable def root (S : Setup P bits) (A : RawCase P bits m q) :=
  (Y.features pm pq).root pm pq (Folded.Threshold.poly (Y.features pm pq).poly r a) S A

end Predictor

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
