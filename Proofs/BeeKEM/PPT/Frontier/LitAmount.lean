module

public import Proofs.BeeKEM.PPT.Frontier.LitBase
public import Proofs.BeeKEM.PPT.Frontier.LitLength
public import Proofs.BeeKEM.PPT.Frontier.LitCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

namespace HistoryClient

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement Levels.Family ClientView
open Inspect (qTag qWho qTarget qSeen)
open TreeStack (size_pair size_unary)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i z : Nat} {A : Type} {enc : A ↪ Word}

open VisibleRoute.Prefix (index)
open TrimClient (memory info nextInfo space)

abbrev Code := (Nat × Nat) × Word → Nat

def Fast (f : Code) :=
  ComputableInPolyTime f (encProd (encProd encUnary encUnary) encBits) encUnary

def amount (f : Code) (w : Word) (M : Nat) (outer req : Word) (len : Nat) : Nat :=
  let j := f ((qTag w,qWho w),qSeen w)
  let x := qWho req
  if qTarget w * (M+1) + x < j ∨ lit outer x = true then len+1 else 0

theorem amount_time {f : Code} {w outer req : A → Word} {M len : A → Nat}
    (fast : Fast f) (hw : ComputableInPolyTime w enc encBits)
    (hm : ComputableInPolyTime M enc encUnary) (ho : ComputableInPolyTime outer enc encBits)
    (hr : ComputableInPolyTime req enc encBits) (hl : ComputableInPolyTime len enc encUnary) :
    ComputableInPolyTime (fun x ↦ amount f (w x) (M x) (outer x) (req x) (len x)) enc encUnary := by
  have zx := (Inspect.qTag_time hw).prod (Inspect.qWho_time hw)
  have a := fast.comp (zx.prod (Inspect.qSeen_time hw))
  have x := Inspect.qWho_time hr
  have start := unary_mul' (Inspect.qTarget_time hw) (unary_add' hm (.const 1))
  have earlier := unary_lt' (unary_add' start x) a
  have light := lit_time ho x
  exact (decide_or earlier (light.decide_eq' (.const true))).ite_decide
    (unary_add' hl (.const 1)) (.const 0)

theorem amount_valid {f : Code} {k j : Nat} {tape : Word}
    (ok : f ((z,k),tape) = j) (g : Veil.Cache (User M) (P z)) (r : Request (User M))
    (bound : Public.boundary g ≤ Q+2) (d l : Nat) :
    TrimClient.Valid (plan j d g l) d
      (amount f (info z k d tape) M (publicCache W z Q g) (requestCode r) l) r := by
  intro x eq
  subst r
  simp only [amount,publicCache,info,requestCode,qTag,qWho,qTarget,qSeen,left_pair,right_pair,unaryWord_length,
    size_unary,ok,lit_value W z Q g x bound,plan,index]
  rfl

theorem resume_eq {τ : Type} (S : Setup P bits) (W : Wire P) (z j k : Nat)
    (C : Actor (User M) (Response (User M) (P z) (bits z)) τ)
    (s : Board M (P z) (bits z) τ) (y : Response (User M) (P z) (bits z))
    (r : Request (User M)) (go : (C.move s.2.2.2.2.2).value = .inr r) :
    ((actor j (S.fill z) k C).resume s y).value =
      ((TrimClient.actor (plan j s.1 s.2.1 (responseCode S W z y).length)
        (S.fill z) k C).resume s y).value := by
  rw [actor_resume _ _ _ _ _ _ r go,TrimClient.actor_resume _ _ _ _ _ _ r go,send_eq]
  dsimp only
  rw [← answer_eq S W z j s.1 s.2.1 r y]
  rfl

end HistoryClient

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
