module

public import Proofs.BeeKEM.PPT.Frontier.RankFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.HistoryClient

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Levels Agreement

def lit (g : Word) (x : Nat) : Bool :=
  let v := get (inboxes (right g)) x
  hasEvent g && (list (readHistory (right g) v)).any fun e ↦
    decide (left (right (right (right e))) = encUnary 2)

theorem lit_value {P : Nat → Suite} {M : Nat} (W : Wire P) (z Q : Nat)
    (s : Veil.Cache (User M) (P z)) (x : User M) (le : Public.boundary s ≤ Q+2) :
    lit (maybeCode (groupCode W z Q) s) x.val = VisibleRoute.lit (Veil.blank s x) := by
  rw [lit, hasEvent_code]
  cases s with
  | none => rfl
  | some g =>
    change g.rank ≤ Q+2 at le
    simp only [Option.isSome_some, Bool.true_and, maybeCode, present, right_pair, inboxes_user,
      readHistory_value W z Q g le x, TreeStack.bits_list, List.any_map, VisibleRoute.lit,
      Veil.blank, Option.elim_some]
    apply congrArg (g.history x).any
    funext e
    simp only [Function.comp_apply, entryCode, entryWord, right_pair]
    cases e.msg <;> simp [Message.rotator, msgCode, addMsg, removeMsg, updateMsg, left_pair]

@[fun_prop] theorem lit_time {A : Type} {enc : A ↪ Word} {g : A → Word} {x : A → Nat}
    (hg : ComputableInPolyTime g enc encBits) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun y ↦ lit (g y) (x y)) enc encBool := by
  have a := right_time hg
  have v := get_time (inboxes_time a) hx
  have hist := (Decoder.list Decoder.bits).computableInPolyTime.comp (readHistory_time a v)
  have e := ComputableInPolyTime.snd enc encBits
  have tag := left_time (right_time (right_time (right_time e)))
  exact bool_and' (hasEvent_time hg) (anyWith (tag.decide_eq' (.const (encUnary 2))) id' hist)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.HistoryClient
