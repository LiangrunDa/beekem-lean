module

public import Proofs.BeeKEM.PPT.Frontier.RepeatFinal
public import Proofs.BeeKEM.Security.SelectLevelsFoldBallot

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Moving

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

def loopLimit (M Q h : Nat) : Nat :=
  pairBudget (pairBudget (M+1) (Q+1)) (listBudget (Q+1) h)

def clipProfile (M Q h : Nat) (r : ProfileCode) : ProfileCode :=
  if (profileEncoding r).length ≤ loopLimit M Q h then r else (([],[]),[])

private theorem trim_length (M Q h : Nat) (r : ProfileCode) :
    (profileEncoding (clipProfile M Q h r)).length ≤ loopLimit M Q h := by
  unfold clipProfile
  split
  · assumption
  simp only [profileEncoding,maskEncoding,length_encProd,encBits_apply,List.length_nil,
    loopLimit,pairBudget]
  omega

private theorem trim_value {M Q h : Nat} (R : Profile M Q) (bound : ∀ i, R.keep i ≤ h) :
    clipProfile M Q h (profileCode R) = profileCode R := by
  unfold clipProfile
  apply ite_eq_left
  simp only [profileEncoding,maskEncoding,profileCode,maskBits,length_encProd,encBits_apply,
    List.length_ofFn,loopLimit,pairBudget]
  exact Nat.add_le_add_left (arrBudget_le (fun i ↦ by rw [unaryWord_length]; exact bound i)) _

def loop {A : Type} (M Q h : A → Nat) (start : A → ProfileCode)
    (step : A × ProfileCode → ProfileCode) (x : A) : ProfileCode :=
  (fun r ↦ clipProfile (M x) (Q x) (h x) (step (x,r)))^[Q x+1]
    (clipProfile (M x) (Q x) (h x) (start x))

variable {A : Type} {enc : A ↪ Word} {M Q h : A → Nat}
    {start : A → ProfileCode} {step : A × ProfileCode → ProfileCode}

private theorem limit_time (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary) :
    ComputableInPolyTime (fun x ↦ loopLimit (M x) (Q x) (h x)) enc encUnary := by
  unfold loopLimit pairBudget listBudget
  fun_prop

private theorem trim_time {r : A → ProfileCode}
    (hl : ComputableInPolyTime (fun x ↦ loopLimit (M x) (Q x) (h x)) enc encUnary)
    (hr : ComputableInPolyTime r enc profileEncoding) :
    ComputableInPolyTime (fun x ↦ clipProfile (M x) (Q x) (h x) (r x)) enc profileEncoding :=
  (unary_le' ((encoding_length profileEncoding).comp hr) hl).ite_decide hr (.const _)

@[fun_prop] theorem loop_time (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hs : ComputableInPolyTime start enc profileEncoding)
    (ht : ComputableInPolyTime step (encProd enc profileEncoding) profileEncoding) :
    ComputableInPolyTime (loop M Q h start step) enc profileEncoding := by
  have hl := limit_time hm hq hh
  have par := ComputableInPolyTime.fst enc profileEncoding
  refine iterateWith (step := fun x r ↦ clipProfile (M x) (Q x) (h x) (step (x,r)))
    id' (unary_add' hq (.const 1)) (trim_time hl hs)
    (trim_time (hl.comp par) ht) hl.polyBounded_length ?_
  intro x i _
  rw [TreeStack.size_unary]
  cases i with
  | zero => exact trim_length ..
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact trim_length ..

theorem loop_value (x : A) {B : Type} (showP : B → Profile (M x) (Q x))
    (init : B) (f : B → B) (ok : start x = profileCode (showP init))
    (go : ∀ b, step (x,profileCode (showP b)) = profileCode (showP (f b)))
    (cap : ∀ b i, (showP b).keep i ≤ h x) :
    loop M Q h start step x = profileCode (showP (f^[Q x+1] init)) := by
  have sim : Function.Semiconj (fun b ↦ profileCode (showP b)) f
      (fun r ↦ clipProfile (M x) (Q x) (h x) (step (x,r))) := by
    intro b
    dsimp only
    rw [go,trim_value _ (cap (f b))]
  rw [loop,ok,trim_value _ (cap init)]
  exact (sim.iterate_right (Q x+1) init).symm

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Moving
