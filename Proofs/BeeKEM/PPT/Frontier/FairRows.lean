module

public import Proofs.BeeKEM.PPT.Frontier.FocusSecurity
public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerRisk

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Phase.Learning
open Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open scoped ENNReal
open Phase.Traffic
open Lottery.AddressSampler (rank)
open Cslib Turing.MultiTapeTM ComputableInPolyTime

namespace FairRows

abbrev width (M Q : Nat) := M+1+(Q+1)

def startIndex {M : Nat} (Q : Nat) (x : User M) : Fin (width M Q) :=
  ⟨x.val,by unfold width; omega⟩

def rowIndex (M : Nat) {Q : Nat} (i : Wide.Slot Q) : Fin (width M Q) :=
  ⟨M+1+i.val,by unfold width; omega⟩

def flags (M Q : Nat) (v : Bits (width M Q)) : Mask M Q :=
  ⟨fun x ↦ v (startIndex Q x),fun i ↦ v (rowIndex M i)⟩

def table (M Q : Nat) (v : Bits (width M Q)) : Pack.Online M Q 1 where
  initial _ := (flags M Q v).initial
  read _ i _ := (flags M Q v).row i

def routine (M Q : Nat) (v : Bits (width M Q)) : Pack.Meter.Routine (table M Q v) where
  initial _ x := ⟨v (startIndex Q x),1⟩
  read _ i _ := ⟨v (rowIndex M i),1⟩
  initial_value _ _ := rfl
  read_value _ _ _ := rfl

abbrev bitsFor (m q : Nat → Nat) : Nat → Nat := fun z ↦ width (m z) (q z)

def sampler (m q r : Nat → Nat) : Sampler m q r (bitsFor m q) (fun _ ↦ 1) (fun _ ↦ 2) where
  positive _ := Nat.zero_lt_one
  rows z _ _ v := table (m z) (q z) ((rank _).symm v)
  field z _ _ := Checkpoints.every (m z) (q z)
  program z _ _ v := ⟨routine (m z) (q z) ((rank _).symm v),1⟩
  read z _ k := Checkpoints.plainCode m q z k

variable {m q r : Nat → Nat} {z : Nat}

theorem probe (j : Fin (Phase.Private.count r z)) (k : Nat)
    (t : Transcript (User (m z))) (re : Replayed t)
    (v : Bits (width (m z) (q z)))
    (valid : ValidMask (Common.all (m z)) k t (flags (m z) (q z) v)) :
    (sampler m q r).probe z j k t (rank _ v) = true := by
  apply (sampler m q r).probe_iff z j k t _ |>.mpr
  apply Book.register re
  refine ⟨0,BatchFit.Prune.of_valid ?_⟩
  simp only [sampler,Equiv.symm_apply_apply]
  exact valid

end FairRows

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
