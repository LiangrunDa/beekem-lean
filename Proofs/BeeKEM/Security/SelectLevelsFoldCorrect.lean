module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCodebookBound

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

namespace Rules

variable (B : Rules m q) (pm : PolyBound m) (pq : PolyBound q)
    (d : Target.Selectors m q) (r a : Nat)

def encode : Codebook m q (Predictor.alphabet m q) where
  poly := (pm.add (PolyBound.const 1)).add pq
  size := B.size
  width := B.poly
  code z k w := Policy.separate (B.read z k w)
  fee := by
    obtain ⟨u,pu,fast⟩ := B.fee
    exact ⟨_,Policy.sep_poly pm pq pu,fun z k pos w ↦ Policy.separate_steps _ (fast z k pos w)⟩

def price (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  let hh := Varying.positive q z
  Screen.Accept k i.val t → Cuts.Full hh k i t ∧ ∃ w, (B.entry z k w).cost hh k i t ≤ L z

def near : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  let hh := Varying.positive q z
  let n := Cuts.total hh k i t
  Screen.Accept k i.val t → Cuts.Full hh k i t ∧
    ∃ w, let e := (B.entry z k w).misses hh k i t
         min e (n-e) ≤ r ∨ Cuts.Size.weight e (n-e) ≤ Nat.log 2 (z^a+1)

theorem price_iff (L : Nat → Nat) :
    RealIff q (B.price d L) ((B.encode pm pq).fits d L) := by
  intro z k _ _ t run
  simp only [price,Codebook.fits,encode]
  apply forall_congr'
  intro hit
  constructor
  · rintro ⟨ok,w,low⟩
    exact ⟨w,(Policy.sep_consistent _ run hit).mpr ok,
      (Policy.serial_cost _ _ _ _ (B.read z k w) run hit ok).le.trans low⟩
  rintro ⟨w,good,low⟩
  have ok := (Policy.sep_consistent _ run hit).mp good
  exact ⟨ok,w,(Policy.serial_cost _ _ _ _ (B.read z k w) run hit ok).ge.trans low⟩

theorem near_iff :
    RealIff q (B.near d r a) ((B.encode pm pq).small d r a) := by
  intro z k _ _ t run
  simp only [near,Codebook.small,encode]
  apply forall_congr'
  intro hit
  constructor
  · rintro ⟨ok,w,small⟩
    exact ⟨w,(Policy.serial_small _ _ _ _ _ run hit ok).mpr small⟩
  rintro ⟨w,small⟩
  have ok := (Policy.sep_consistent (B.read z k w) run hit).mp small.1
  exact ⟨ok,w,(Policy.serial_small _ _ _ _ _ run hit ok).mp small⟩

theorem correct : RealSub q (B.near d r a)
    ((B.encode pm pq).fits d (Folded.Threshold.cost (Predictor.alphabet m q) r a)) :=
  fun z k pos le t run yes ↦ (B.encode pm pq).small_sub d r a z k pos le t run
    ((B.near_iff pm pq d r a z k pos le t run).mp yes)

end Rules

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
