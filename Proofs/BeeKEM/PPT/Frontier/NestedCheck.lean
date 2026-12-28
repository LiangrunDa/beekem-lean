module

public import Proofs.BeeKEM.PPT.Frontier.NestedCode
public import Proofs.BeeKEM.PPT.Frontier.NestedMirror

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

namespace Pieces

open Inspect Common.Pack
open Levels.Survives.Focus (atSlot keep)
variable {M Q : Nat} {A : Type} {enc : A ↪ Word}

variable {P : Nat → Suite} {bits m q r d : Nat → Nat} {S : Setup P bits}

def one (m q d : Nat → Nat) (e : Nat) (x : (Nat × Nat) × Word) (i : Nat) : Bool :=
  let z := x.1.1
  let k := x.1.2
  let dg := left x.2
  let log := chosenLog i (left (right x.2))
  mirrorTest (m z) (q z) e k dg log ||
    EndClient.sieve m q d (x.1,pair dg (pair log (right (right x.2))))

def scan (m q d : Nat → Nat) (e : Nat) : EndClient.Code :=
  fun x ↦ allBelow (q x.1.1+1) (one m q d e x)

theorem scan_fast (sz : Sizes S m q r) (time : ComputableInPolyTime d encUnary encUnary)
    (e : Nat) : EndClient.Fast (scan m q d e) := by
  let src := encProd (encProd encUnary encUnary) encBits
  have par := ComputableInPolyTime.fst src encUnary
  have ix := ComputableInPolyTime.snd src encUnary
  have z := par.fst'.fst'
  have k := par.fst'.snd'
  have dg := left_time par.snd'
  have log := chosenLog_time ix (left_time (right_time par.snd'))
  have h := mirrorTest_time e (sz.members.comp z) (sz.queries.comp z) k dg log
  have h₂ := EndClient.sieve_fast sz time
  unfold EndClient.Fast at h₂
  have y := h₂.comp (par.fst'.prod (pair_time dg (pair_time log (right_time (right_time par.snd')))))
  have self := ComputableInPolyTime.id' (encIn := src)
  exact allBelow_time (f := one m q d e) (unary_add' (sz.queries.comp self.fst'.fst') (.const 1))
    (bool_or' h y)

theorem one_iff (d : Nat → Nat) (e z k : Nat) (t : Transcript (User (m z)))
    (real : Serial 1 t.log) (h : DagBound (q z) t.dag) (i : Wide.Slot (q z)) :
    one m q d e ((z,k), reportCode (q z) t) i.val = true ↔
      Good (q z) k e (d z) (atSlot i t) := by
  simp only [one,reportCode,left_pair,right_pair,chosenLog_value,Bool.or_eq_true]
  exact or_congr (mirrorTest_serial e k (atSlot i t) (chosen_serial i real) h)
    (EndClient.sieve_iff d z k (atSlot i t) h)

theorem scan_iff (d : Nat → Nat) (e z k : Nat) (t : Transcript (User (m z)))
    (real : Replayed t) (h : DagBound (q z) t.dag) :
    (EndClient.test m q (scan m q d e) z k t).value = true ↔ Each (q z) k e (d z) t := by
  simp only [EndClient.test,scan,allBelow_iff,Each]
  exact forall_congr' fun i ↦ one_iff d e z k t real.serial h i

end Pieces

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
