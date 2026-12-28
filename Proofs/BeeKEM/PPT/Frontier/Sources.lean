module

public import Proofs.BeeKEM.PPT.Frontier.Range
public import Proofs.BeeKEM.PPT.Samplers
import CslibFrontier.Tactic.RealizePPT

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits : Nat → Nat}

def frame : Word × Word → Word := encProd encBits encBits

structure LocalTime (C : Local) : Prop where
  pair : ComputableInPolyTime C.pair (encProd encUnary encBits) (encProd encBits encBits)
  share : ComputableInPolyTime C.share (encProd encUnary (encProd encBits encBits)) encBits
  encrypt : ComputableInPolyTime C.encrypt
    (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBits

variable (S : Setup P bits) (C : Local)

noncomputable def drawKey (b : Bool) (z : Nat) : ProbComp Word := do
  let t ← BitString.sampleList (S.pairs z).length
  let u ← BitString.sampleList (S.pairs z).length
  let k ← BitString.sampleList (bits z)
  let p := C.pair (z,t)
  let y := (C.pair (z,u)).1
  return frame (frame (p.1,y),if b then C.share (z,y,p.2) else k)

noncomputable def drawRoot (b : Bool) (z : Nat) : ProbComp Word := do
  let t ← BitString.sampleList (S.pairs z).length
  let k ← BitString.sampleList (bits z)
  let p := C.pair (z,t)
  return frame (p.1,if b then p.2 else k)

noncomputable def drawCipher (z : Nat) (x : Word) : ProbComp Word := do
  let k ← BitString.sampleList (bits z)
  let t ← BitString.sampleList (S.coins z).length
  return C.encrypt (((z,x),k),t)

theorem draw_key_law (b : Bool) (z : Nat) :
    ProbComp.eval (drawKey S C b z) = sampleKey S C frame b z := by
  simp only [drawKey,ProbComp.eval_bind,BitString.eval_sampleList,ProbComp.eval_pure,
    sampleKey,toss_eq,PMF.map,Function.comp_def]

theorem draw_root_law (b : Bool) (z : Nat) :
    ProbComp.eval (drawRoot S C b z) = sampleRoot S C frame b z := by
  simp only [drawRoot,ProbComp.eval_bind,BitString.eval_sampleList,ProbComp.eval_pure,
    sampleRoot,toss_eq,PMF.map,Function.comp_def]

theorem draw_cipher_law (z : Nat) (x : Word) :
    ProbComp.eval (drawCipher S C z x) = sampleCipher S C z x := by
  simp only [drawCipher,ProbComp.eval_bind,BitString.eval_sampleList,ProbComp.eval_pure,
    sampleCipher,toss_eq,PMF.map,Function.comp_def]

variable {S C}
    (pb : ComputableInPolyTime bits encUnary encUnary)
    (pp : ComputableInPolyTime (fun z ↦ (S.pairs z).length) encUnary encUnary)
    (pc : ComputableInPolyTime (fun z ↦ (S.coins z).length) encUnary encUnary)
    (time : LocalTime C)

include pb time

include pp in
theorem draw_key_time (b : Bool) : IsPPTOn encUnary encBits (drawKey S C b) := by
  have pair := time.pair
  have share := time.share
  unfold drawKey frame
  cases b <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> realize_ppt

include pp in
theorem draw_root_time (b : Bool) : IsPPTOn encUnary encBits (drawRoot S C b) := by
  have pair := time.pair
  unfold drawRoot frame
  cases b <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> realize_ppt

include pc in
theorem draw_cipher_time : IsPPT encBits (drawCipher S C) := by
  have code := time.encrypt
  realize_ppt [drawCipher]

end Proofs.BeeKEM.Security.PPT.Frontier
