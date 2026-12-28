module

public import Proofs.BeeKEM.PPT.Frontier.MachineCommandBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Machine

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide
open Inspect (qTag_time qWho_time qOp_time)

variable {A : Type} {enc : A ↪ Word} {M : A → Nat} {w : A → Word}

private theorem users_time (hM : ComputableInPolyTime M enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x ↦ encList encUnary
      (((viewRead (w x)).map (user (M x))).map Fin.val)) enc encBits := by
  have limit := ComputableInPolyTime.fst encUnary encUnary
  have idx := ComputableInPolyTime.snd encUnary encUnary
  have ids := mapWith (unary_min.comp (idx.prod limit)) hM (viewRead_time hw)
  simp only [List.map_map]
  exact ids.of_enc_eq fun _ ↦ rfl

private theorem candidate_time (hM : ComputableInPolyTime M enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x ↦ requestCode (candidate (M x) (w x))) enc encBits := by
  have tag := qTag_time hw
  have u := TreeStack.unary_time (unary_min.comp ((qWho_time hw).prod hM))
  have arg := left_time (right_time (right_time hw))
  have target := TreeStack.unary_time (unary_min.comp ((length_bits.comp arg).prod hM))
  have recipient := TreeStack.unary_time (unary_min.comp ((qOp_time hw).prod hM))
  have counter : ComputableInPolyTime
      (fun a ↦ encNat (Decoder.nat.decode (left (right (right (w a)))))) enc encBits :=
    (Decoder.nat.computableInPolyTime.comp arg).of_enc_eq fun _ ↦ rfl
  have users := pair_time u (pair_time (users_time hM arg) (.const []))
  have member := pair_time u (pair_time target (.const []))
  have single := pair_time u (.const (pair [] []))
  have localId := pair_time u (pair_time counter (.const []))
  have dest := pair_time u (pair_time counter recipient)
  have code_ite {N : Nat} (p : Prop) [Decidable p] (r s : Request (User N)) :
      requestCode (if p then r else s) = if p then requestCode r else requestCode s :=
    apply_ite requestCode p r s
  simp only [candidate, code_ite]
  simp only [requestCode]
  exact (tag.decide_eq' (.const 0)).ite_decide (pair_time (.const (encUnary 0)) users)
    ((tag.decide_eq' (.const 1)).ite_decide (pair_time (.const (encUnary 1)) member)
    ((tag.decide_eq' (.const 2)).ite_decide (pair_time (.const (encUnary 2)) member)
    ((tag.decide_eq' (.const 3)).ite_decide (pair_time (.const (encUnary 3)) single)
    ((tag.decide_eq' (.const 4)).ite_decide (pair_time (.const (encUnary 4)) localId)
    ((tag.decide_eq' (.const 5)).ite_decide (pair_time (.const (encUnary 5)) single)
    ((tag.decide_eq' (.const 6)).ite_decide (pair_time (.const (encUnary 6)) localId)
      (pair_time (.const (encUnary 7)) dest)))))))

theorem command_parse (M : Nat) (v : Output) :
    command requestCode (parse M v) =
      if v.1 then (true,v.2.1,[])
      else if requestCode (candidate M v.2.2) = v.2.2 then (false,false,v.2.2)
      else (true,false,[]) := by
  unfold parse
  split
  · rfl
  split
  next eq => rw [command, eq]
  · rfl

theorem parse_time {v : A → Output} (hM : ComputableInPolyTime M enc encUnary)
    (hv : ComputableInPolyTime v enc (encProd encBool (encProd encBool encBits))) :
    ComputableInPolyTime (fun x ↦ command requestCode (parse (M x) (v x))) enc
      (encProd encBool (encProd encBool encBits)) := by
  have word := hv.snd'.snd'
  have valid := (candidate_time hM word).decide_eq' word
  simp only [command_parse]
  exact hv.fst'.ite ((ComputableInPolyTime.const true).prod (hv.snd'.fst'.prod (.const [])))
    (valid.ite_decide ((ComputableInPolyTime.const false).prod
      ((ComputableInPolyTime.const false).prod word)) (.const (true,false,[])))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Machine
