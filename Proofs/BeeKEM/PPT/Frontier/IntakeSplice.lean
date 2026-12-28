module

public import Proofs.BeeKEM.PPT.Frontier.IntakeSource

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r Q R : Nat → Nat} {S : Setup P bits} {W : Wire P}
local notation "H" => Varying.height q

def swapTable (extra : Bool) (mask s peers : Word) : Word × Word :=
  let top := left (left s)
  let tape := right top
  let src := left (left tape)
  let draw := left src
  let v := splice extra (mask, left draw, peers)
  let tape' := pair (pair (pair (pair v.1 (right draw)) (right src)) (right (left tape))) (right tape)
  (pair (pair (pair (left top) tape') (right (left s))) (right s), v.2)

def packKey (x : (Word × Nat) × Word) : Word :=
  let t := right (right x.2)
  let block := left (right t)
  let v := swapTable true x.1.1 (left t) (right block)
  pair (pair (encNat x.1.2) (right (left x.2)))
    (pair (left (right x.2)) (pair v.1 (pair (pair (left block) v.2) (right (right t)))))

def packEnc (x : (Word × Nat) × Word) : Word :=
  let t := right (right x.2)
  let block := right (left t)
  let v := swapTable false x.1.1 (left (left t)) (right block)
  pair (pair (encNat x.1.2) (right (left x.2)))
    (pair (left (right x.2)) (pair (pair v.1 (pair (left block) (Training.poolWord v.2))) (right t)))

section Time

variable {A : Type} {enc : A ↪ Word} {mask s peers : A → Word}

private theorem swapTable_time (extra : Bool) (hm : ComputableInPolyTime mask enc encBits)
    (hs : ComputableInPolyTime s enc encBits) (hp : ComputableInPolyTime peers enc encBits) :
    ComputableInPolyTime (fun a ↦ swapTable extra (mask a) (s a) (peers a))
      enc (encProd encBits encBits) := by
  have top := left_time (left_time hs)
  have tape := right_time top
  have src := left_time (left_time tape)
  have draw := left_time src
  have v := (splice_time extra).comp (hm.prod ((left_time draw).prod hp))
  have ts := pair_time (pair_time (pair_time (pair_time v.fst' (right_time draw)) (right_time src))
    (right_time (left_time tape))) (right_time tape)
  exact (pair_time (pair_time (pair_time (left_time top) ts)
    (right_time (left_time hs))) (right_time hs)).prod v.snd'

private theorem pool_time (hp : ComputableInPolyTime peers enc encBits) :
    ComputableInPolyTime (fun a ↦ Training.poolWord (peers a)) enc encBits := by
  unfold Training.poolWord
  refine tab_time (len_time hp) ?_
  exact left_time (get_time (hp.comp (ComputableInPolyTime.fst enc encUnary))
    (ComputableInPolyTime.snd enc encUnary))

theorem packKey_time :
    ComputableInPolyTime packKey (encProd (encProd encBits encNat) encBits) encBits := by
  have h := ComputableInPolyTime.fst (encProd encBits encNat) encBits
  have w := ComputableInPolyTime.snd (encProd encBits encNat) encBits
  have t := right_time (right_time w)
  have block := left_time (right_time t)
  have v := swapTable_time true h.fst' (left_time t) (right_time block)
  have addr := pair_time (h.snd'.of_enc_eq (g := fun x ↦ encNat x.1.2) (fun _ ↦ rfl))
    (right_time (left_time w))
  exact pair_time addr (pair_time (left_time (right_time w))
    (pair_time v.fst' (pair_time (pair_time (left_time block) v.snd') (right_time (right_time t)))))

theorem packEnc_time :
    ComputableInPolyTime packEnc (encProd (encProd encBits encNat) encBits) encBits := by
  have h := ComputableInPolyTime.fst (encProd encBits encNat) encBits
  have w := ComputableInPolyTime.snd (encProd encBits encNat) encBits
  have t := right_time (right_time w)
  have block := right_time (left_time t)
  have v := swapTable_time false h.fst' (left_time (left_time t)) (right_time block)
  have addr := pair_time (h.snd'.of_enc_eq (g := fun x ↦ encNat x.1.2) (fun _ ↦ rfl))
    (right_time (left_time w))
  exact pair_time addr (pair_time (left_time (right_time w))
    (pair_time (pair_time v.fst' (pair_time (left_time block) (pool_time v.snd'))) (right_time t)))

end Time

private theorem pool_value (S : Setup P bits) (W : Wire P) (z : Nat)
    {n : Nat} (v : Fin n → Batch.Pair (P z)) :
    Training.poolWord (arr fun j ↦ pairCode S W z (v j)) = publicCode W z (Prod.fst ∘ v) := by
  rw [Training.poolWord,len_arr,publicCode]
  apply tab_eq
  intro i
  rw [get_arr,pairCode,left_pair]
  rfl

private theorem swapTable_value (p : Inputs S W m q r) (z : Nat)
    (s : Levels.Groups.FlexTape (P z) (bits z) (m z) (q z) (H z))
    (v : Names (P z) (m z) (q z) (H z)) (b : Bool) (x u u' : Word)
    (eq : splice b (x, namesCode S W z (scene s), u) =
      (arr (fun j ↦ pairCode S W z (v ((Wide.code (m z) (q z) (H z)).symm j))), u')) :
    swapTable b x (p.tagged.code z s) u = (p.tagged.code z (rename s v), u') := by
  let head := (p.publicKeys.both p.pairs).both (Source.bits p.size.secret)
  let rows := (p.pairs.both p.extra).vector p.size.height
  let keys := p.keys.vector p.size.height
  change swapTable b x (pair (pair (pair (head.code z s.1.1.1) (p.reserve.code z s.1.1.2))
    (rows.code z s.1.2)) (keys.code z s.2)) u = _
  simp only [swapTable,reserve_value,left_pair,right_pair]
  unfold scene at eq
  rw [eq]
  rfl

theorem packKey_value (p : Inputs S W m q r) (a : ComputableInPolyTime Q encUnary encNat)
    (c : ComputableInPolyTime R encUnary encNat) (z : Nat) (M : Order (m z) (q z) (H z))
    (t : KeyTape (P z) (bits z) (m z) (q z) (H z)) (x : Word)
    (ok : ∀ j, readBit x j.val = M t.1 j) (i : Nat) :
    packKey ((x,i),(keySource p a).code z t) =
      (p.shared c p.tagged (unary_add' p.size.size (.const 1))).code z
        ((i,t.1.2),(keySwap M t).2) := by
  let w := t.2.2
  let e := Wide.code (m z) (q z) (H z)
  let data := ((scene w.1).1,w.2.1.2)
  let v := exchangeAlongSucc e (M t.1) data
  let peers := arr fun j ↦ pairCode S W z (w.2.1.2 j)
  have sw := swapTable_value p z w.1 v.1 true x peers
    (arr fun j ↦ pairCode S W z (v.2 j)) (splice_code_succ e (pairCode S W z) (M t.1) x ok data)
  let tape := pair (p.tagged.code z w.1)
    (pair (pair (pairCode S W z w.2.1.1) peers) (extraCode p z w.2.2))
  change packKey ((x,i),pair (pair (encNat t.1.1) (encNat t.1.2)) (pair (encNat t.2.1) tape)) = _
  simp only [packKey,tape,left_pair,right_pair,sw]
  rfl

theorem packEnc_value (p : Inputs S W m q r) (a : ComputableInPolyTime Q encUnary encNat)
    (c : ComputableInPolyTime R encUnary encNat) (z : Nat) (M : Order (m z) (q z) (H z))
    (t : EncTape (P z) (bits z) (m z) (q z) (H z)) (x : Word)
    (ok : ∀ j, readBit x j.val = M t.1 j) (i : Nat) :
    packEnc ((x,i),(encSource p a).code z t) =
      (p.encrypted c p.tagged).code z ((i,t.1.2),(encSwap M t).2) := by
  let w := t.2.2
  let e := Wide.code (m z) (q z) (H z)
  let data := ((scene w.1.1).1,w.1.2.2)
  let v := exchangeAlong e (M t.1) data
  let peers := arr fun j ↦ pairCode S W z (w.1.2.2 j)
  have sw := swapTable_value p z w.1.1 v.1 false x peers
    (arr fun j ↦ pairCode S W z (v.2 j)) (splice_code e (pairCode S W z) (M t.1) x ok data)
  let tape := pair (pair (p.tagged.code z w.1.1) (pair (W.pk z w.1.2.1) peers))
    (extraCode p z w.2)
  change packEnc ((x,i),pair (pair (encNat t.1.1) (encNat t.1.2)) (pair (encNat t.2.1) tape)) = _
  simp only [packEnc,tape,left_pair,right_pair,sw,pool_value]
  rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
