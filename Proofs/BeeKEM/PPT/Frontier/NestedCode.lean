module

public import Proofs.BeeKEM.PPT.Frontier.NestedMoveBase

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

def pickCode (i : Nat) (x : Word) : Word :=
  if qTag x = 4 then
    if qOp x = i+1 then x else pair (encUnary 6) (pair (left (right x)) (pair [] []))
  else x

def chosenLog (i : Nat) (xs : Word) : Word :=
  encList encBits ((list xs).map (pickCode i))

theorem pickCode_value (i : Wide.Slot Q) (x : Query (User M)) :
    pickCode i.val (queryCode x) = queryCode (keep i x) := by
  cases x <;> simp [pickCode,keep,queryCode,qTag,qOp,qSeen,left_pair,right_pair]
  split <;> rfl

theorem chosenLog_value (i : Wide.Slot Q) (t : Transcript (User M)) :
    chosenLog i.val (logCode t.log) = logCode (atSlot i t).log := by
  rw [chosenLog,list_logCode]
  simp only [atSlot, logCode, List.map_map, Function.comp_def, pickCode_value]

theorem keep_issue (i : Wide.Slot Q) (x : Query (User M)) : issued (keep i x) = issued x := by
  cases x <;> try rfl
  rw [keep]
  split <;> rfl

theorem chosen_serial (i : Wide.Slot Q) {n : Nat} {xs : List (Query (User M))} (s : Serial n xs) :
    Serial n (xs.map (keep i)) := by
  induction xs generalizing n with
  | nil => trivial
  | cons x xs ih =>
    rw [List.map_cons,Serial,keep_issue]
    exact Or.imp (fun h ↦ ⟨h.1,ih h.2⟩) (fun h ↦ ⟨h.1,ih h.2⟩) ((Serial.eq_2 ..).mp s)

@[fun_prop] theorem pickCode_time {i : A → Nat} {x : A → Word}
    (hi : ComputableInPolyTime i enc encUnary) (hx : ComputableInPolyTime x enc encBits) :
    ComputableInPolyTime (fun a ↦ pickCode (i a) (x a)) enc encBits := by
  have hid := pair_time (.const (encUnary 6)) (pair_time (left_time (right_time hx))
    (.const (pair [] [])))
  exact ((qTag_time hx).decide_eq' (.const 4)).ite_decide
    (((qOp_time hx).decide_eq' (unary_add' hi (.const 1))).ite_decide hx hid) hx

@[fun_prop] theorem chosenLog_time {i : A → Nat} {x : A → Word}
    (hi : ComputableInPolyTime i enc encUnary) (hx : ComputableInPolyTime x enc encBits) :
    ComputableInPolyTime (fun a ↦ chosenLog (i a) (x a)) enc encBits := by
  have line := pickCode_time (hi.comp (ComputableInPolyTime.fst enc encBits))
    (ComputableInPolyTime.snd enc encBits)
  exact (mapWith line id' ((Decoder.list Decoder.bits).computableInPolyTime.comp hx)).of_enc_eq
    fun _ ↦ rfl

end Pieces

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
