module

public import Proofs.BeeKEM.PPT.Frontier.Restore

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r Q : Nat → Nat} {S : Setup P bits} {W : Wire P}

private def dropHead (w : Word) : Word :=
  tab (len w - 1) fun j ↦ get w (j + 1)

private theorem dropHead_value {N : Nat} (v : Fin (N+1) → Word) :
    dropHead (arr v) = arr (fun j : Fin N ↦ v j.succ) := by
  rw [dropHead, len_arr, Nat.add_sub_cancel]
  exact tab_eq fun j ↦ get_arr v j.succ

private theorem dropHead_time {A : Type} {enc : A ↪ Word} {w : A → Word}
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a ↦ dropHead (w a)) enc encBits := by
  have base := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  exact tab_time (unary_sub' (len_time hw) (.const 1))
    (get_time (hw.comp base) (unary_add' j (.const 1)))

private def taggedView (p : Inputs S W m q r) (b : Boxes p) : Expand := fun z i e x ↦
  let base := left (left x)
  let focus := left (right x)
  let allPeers := right (right x)
  let aux := get allPeers 0
  let peers := dropHead allPeers
  let keys := right e
  let ct := encryptMany b.encrypt z (right (up base i)) (dropHead keys) (dropHead (left e))
  let path := restore p.program b.encrypt z i base peers focus ct (message S z (S.fill z))
  let answers := flexAnswers p.program z i (right base) (right (left x)) aux (get keys 0)
  pair peers (pair (context base) (pair aux (pair path answers)))

private theorem taggedView_time (p : Inputs S W m q r) (b : Boxes p) :
    Expands (taggedView p b) := by
  let params := encProd encUnary encUnary
  let input := encProd params encBits
  have a := ComputableInPolyTime.fst input encBits
  have x := ComputableInPolyTime.snd input encBits
  have h := (ComputableInPolyTime.fst params encBits).comp a
  have z := h.fst'
  have i := h.snd'
  have e := (ComputableInPolyTime.snd params encBits).comp a
  have base := left_time (left_time x)
  have focus := left_time (right_time x)
  have allPeers := right_time (right_time x)
  have aux := get_time allPeers (.const 0)
  have peers := dropHead_time allPeers
  have keys := right_time e
  have ct := encryptMany_time b.time z (right_time (up_time base i))
    (dropHead_time keys) (dropHead_time (left_time e))
  have path := restore_time p.good.time b.time z i base peers focus ct
    ((pad_time p.size p.good).comp z)
  have answers := flexAnswers_time p.good.time z i (right_time base) (right_time (left_time x))
    aux (get_time keys (.const 0))
  exact pair_time peers (pair_time (right_time (left_time base))
    (pair_time aux (pair_time path answers)))

private theorem taggedView_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat)
    {X : Type} {H N : Nat} (write : X → Word)
    (D : Flex.Delivery (P z) X (bits z) H N) (shape : D.fill = S.fill z) (i : Fin H)
    (s : Flex.Private (P z) X (bits z) H N) (pub : Batch.Public (P z) (N+1))
    (coins : Fin (N+1) → (P z).Coins) (keys : Fin (N+1) → (P z).DK) :
    let y := Flex.remaining pub
    let ct := Batch.encrypt (P := P z) (Flex.tail keys) (D.above i s y).2 (Flex.tail coins)
    taggedView p b z i.val (extras p z coins keys) (pair (tags p z write s) (publicInput W z pub)) =
      flexViewCode S W z y.peer (write s.1.1.2) (pub.peer 0)
        (D.rebuild i s y (y.pack (D.above i s y).1 ct)) (Flex.replies i s (pub.peer 0) (keys 0)) := by
  intro y ct
  have ext : extras p z coins keys = pair (arr fun j ↦ p.coin.code z (coins j))
      (arr fun j ↦ List.ofFn (S.enc z (keys j))) := rfl
  have inp : publicInput W z pub = pair (W.pk z pub.focus) (publicCode W z pub.peer) := rfl
  have aux : get (publicCode W z pub.peer) 0 = W.pk z (pub.peer 0) :=
    get_arr (fun j ↦ W.pk z (pub.peer j)) 0
  have key : get (arr fun j ↦ List.ofFn (S.enc z (keys j))) 0 = List.ofFn (S.enc z (keys 0)) :=
    get_arr (fun j ↦ List.ofFn (S.enc z (keys j))) 0
  have peers : dropHead (publicCode W z pub.peer) = publicCode W z y.peer :=
    dropHead_value (fun j ↦ W.pk z (pub.peer j))
  have msg : right (up (store p z write s.1) i.val) = message S z (D.above i s y).2 := by
    rw [up_store p z write s.1 i y.peer D.fill, pairCode, right_pair]
    rfl
  simp only [taggedView, ext, inp, tags, left_pair, right_pair, aux, key, peers, msg,
    context_store, rows_store, flexAnswers_value, dropHead_value]
  erw [encryptMany_value p b z (D.above i s y).2 (Flex.tail keys) (Flex.tail coins),
    ← shape, restore_value p b z write s.1 y ct D.fill i]
  rfl

theorem observe_flex_key {p : Inputs S W m q r} {D : FlexPlans P bits m q Q} {f : Observer}
    (b : Boxes p) (pos : ComputableInPolyTime Q encUnary encNat)
    (shape : FlexShape S D) (time : Time f) (read : FlexReads p D f)
    (V : Flex.Machine.Devices D) :
    KeyBatch p p.tagged (n := fun z ↦ sizes m q (Varying.height q) z + 1)
      (fun z k ↦ Flex.Machine.hk (V z k)) := by
  refine ⟨route Q (Varying.height q) (taggedView p b) f,
    route_time pos p.size.height (taggedView_time p b) time, ?_⟩
  intro z k a s y coins keys
  change route Q (Varying.height q) (taggedView p b) f (((z,k),extras p z coins keys),
      pair (address a) (pair (tags p z (p.reserve.code z) s) (publicInput W z y))) =
    (Flex.Machine.hk (V z k) a s y coins keys).value
  cases hit : Flex.Machine.target (Q z) (Varying.height q z) a with
  | none => rw [route_no hit, Flex.Machine.hk, hit]
  | some t =>
    rw [route_yes hit, Flex.Machine.hk, hit]
    simp only [Flex.Machine.hkr_value]
    rw [taggedView_value p b z (p.reserve.code z) (D z k t.index t.branch)
      (shape z k t.index t.branch) t.layer s y coins keys]
    exact congrArg (Flex.Machine.answer t.branch) (read z k t.index t.branch _ _ _ _ _)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
