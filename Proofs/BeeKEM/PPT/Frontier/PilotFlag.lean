module

public import Proofs.BeeKEM.PPT.Frontier.PilotDecision

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Pilot

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Training (Draws side)
open Lottery.AddressSampler (rank)

variable {M Q : Nat}

abbrev span (M Q : Nat) := (M+1) + (Q+1) + 1
abbrev width (m q : Nat → Nat) := fun z ↦ span (m z) (q z)

def closed (M Q : Nat) : Mask M Q := ⟨fun _ ↦ false,fun _ ↦ false⟩

def digits (F : Mask M Q) (on : Bool) : Fin (span M Q) → Bool :=
  Fin.append (Fin.append F.initial F.row) (fun _ : Fin 1 ↦ on)

def word (v : Option (Mask M Q)) : Word :=
  List.ofFn (digits (v.getD (closed M Q)) v.isSome)

def pack (v : Option (Mask M Q)) : Fin (2 ^ span M Q) :=
  rank _ (digits (v.getD (closed M Q)) v.isSome)

def unpack (M Q : Nat) (d : Fin (2 ^ span M Q)) : Mask M Q :=
  let f := (rank _).symm d
  ⟨fun u ↦ f ((u.castAdd (Q+1)).castAdd 1),
   fun j ↦ f ((Fin.natAdd (M+1) j).castAdd 1)⟩

theorem pack_eq (m q : Nat → Nat) (z : Nat) (v : Option (Mask (m z) (q z))) :
    toss (r := width m q) (z := z) (pack v) = word v :=
  congrArg List.ofFn ((rank _).symm_apply_apply _)

theorem unpack_pack (v : Option (Mask M Q)) :
    unpack M Q (pack v) = v.getD (closed M Q) := by
  unfold unpack pack
  rw [Equiv.symm_apply_apply]
  simp only [digits,Fin.append_left,Fin.append_right]

theorem some_word (F : Mask M Q) :
    word (some F) = (maskBits F).1 ++ (maskBits F).2 ++ [true] := by
  rw [word,digits,List.ofFn_fin_append,List.ofFn_fin_append]
  rfl

theorem none_word (M Q : Nat) :
    word (none : Option (Mask M Q)) = List.replicate (span M Q) false := by
  have zero : digits (closed M Q) false = fun _ ↦ false := by
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro u
        simp [digits,closed]
      · intro k
        simp [digits,closed]
    intro i
    simp [digits]
  change List.ofFn (digits (closed M Q) false) = _
  rw [zero,List.ofFn_const]

theorem word_injective (M Q : Nat) : Function.Injective (@word M Q) := by
  intro v w eq
  have same : digits (v.getD (closed M Q)) v.isSome =
      digits (w.getD (closed M Q)) w.isSome := List.ofFn_injective eq
  have first : v.getD (closed M Q) = w.getD (closed M Q) :=
    (unpack_pack v).symm.trans ((congrArg (unpack M Q)
      (congrArg (rank _) same)).trans (unpack_pack w))
  have flag := congrFun same (Fin.natAdd (M+1+(Q+1)) (0 : Fin 1))
  simp only [digits,Fin.append_right] at flag
  cases v <;> cases w <;> simp_all

theorem width_time (p : Inputs S W m q r) :
    ComputableInPolyTime (width m q) encUnary encUnary :=
  unary_add' (unary_add' (unary_add' p.size.members (.const 1))
    (unary_add' p.size.queries (.const 1))) (.const 1)

end Pilot

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
