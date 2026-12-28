module

public import Proofs.BeeKEM.PPT.Frontier.IntakeSource

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Oracle
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.Meter (Generator)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

local notation "H" => Varying.height q

def openingWords (M Q j : Nat) (v tag : Word) (b : Bool) (i : Nat) (recipient : Word) :
    Word × Word :=
  let d := left (left (left (right (left (left v)))))
  (writeTab (Q+1) (tagTable (right d)) j tag,
    tab (M+1) fun u ↦ if b && decide (u+1 = i) then recipient else left (get (left d) u))

def openKey (m q : Nat → Nat) (b : Bool) : ((Nat × Nat) × Word) × Word → Word × Word :=
  fun x ↦
    let z := x.1.1.1
    let pos := right x.2
    let i := ofBits (left pos)
    let t := right pos
    let recipient := right (left x.1.2)
    let peers := right (left (right t))
    let tag := if i = 0 then recipient else left (get peers 0)
    openingWords (m z) (q z) x.1.1.2 (left t) tag b i recipient

def openEnc (m q : Nat → Nat) : (Nat × Nat) × Word → Word × Word :=
  fun x ↦
    let z := x.1.1
    let v := left (left (right (right x.2)))
    let tag := left (left (left (left (left v))))
    openingWords (m z) (q z) x.1.2 v tag false 0 tag

private theorem openingWords_time {A : Type} {enc : A ↪ Word} {M Q j i : A → Nat}
    {v tag recipient : A → Word} (b : Bool) (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hv : ComputableInPolyTime v enc encBits) (ht : ComputableInPolyTime tag enc encBits)
    (hi : ComputableInPolyTime i enc encNat) (hr : ComputableInPolyTime recipient enc encBits) :
    ComputableInPolyTime (fun x ↦ openingWords (M x) (Q x) (j x) (v x) (tag x) b (i x)
      (recipient x)) enc (encProd encBits encBits) := by
  have d := left_time (left_time (left_time (right_time (left_time (left_time hv)))))
  have labels := writeTab_time (unary_add' hq (.const 1)) (tagTable_time.comp (right_time d)) hj ht
  have a := ComputableInPolyTime.fst enc encUnary
  have u := ComputableInPolyTime.snd enc encUnary
  have number := unary_to_binary.comp (unary_add' u (.const 1))
  have hit := bool_and' (.const b) (number.decide_eq' (hi.comp a))
  have pk := left_time (get_time ((left_time d).comp a) u)
  exact labels.prod (tab_time (unary_add' hm (.const 1)) (hit.ite (hr.comp a) pk))

theorem openKey_time (p : Inputs S W m q r) (b : Bool) :
    ComputableInPolyTime (openKey m q b)
      (encProd (encProd (encProd encUnary encUnary) encBits) encBits)
      (encProd encBits encBits) := by
  let front := encProd (encProd encUnary encUnary) encBits
  have head := ComputableInPolyTime.fst front encBits
  have z := head.fst'.fst'
  have pos := right_time (ComputableInPolyTime.snd front encBits)
  have i := bitsToNat.comp (left_time pos)
  have t := right_time pos
  have recipient := right_time (left_time head.snd')
  have peers := right_time (left_time (right_time t))
  have tag := (i.decide_eq' (.const 0)).ite_decide recipient (left_time (get_time peers (.const 0)))
  exact openingWords_time b (p.size.members.comp z) (p.size.queries.comp z)
    head.fst'.snd' (left_time t) tag i recipient

theorem openEnc_time (p : Inputs S W m q r) :
    ComputableInPolyTime (openEnc m q) (encProd (encProd encUnary encUnary) encBits)
      (encProd encBits encBits) := by
  let front := encProd encUnary encUnary
  have head := ComputableInPolyTime.fst front encBits
  have v := left_time (left_time (right_time (right_time (ComputableInPolyTime.snd front encBits))))
  have tag := left_time (left_time (left_time (left_time (left_time v))))
  exact openingWords_time false (p.size.members.comp head.fst') (p.size.queries.comp head.fst')
    head.snd' v tag (.const 0) tag

private theorem both_code {X Y : Nat → Type} {G : ∀ z, Generator (X z)}
    {J : ∀ z, Generator (Y z)} (s : Source G) (t : Source J) (z : Nat) (x : X z × Y z) :
    (s.both t).code z x = pair (s.code z x.1) (t.code z x.2) := rfl

private theorem tagged_code (p : Inputs S W m q r) (z : Nat)
    (v : Levels.Groups.FlexTape (P z) (bits z) (m z) (q z) (H z)) :
    p.tagged.code z v =
      pair (pair (pair (pair (pair (W.pk z v.1.1.1.1.1) (pairCode S W z v.1.1.1.1.2))
        (List.ofFn v.1.1.1.2)) (p.reserve.code z v.1.1.2)) (layersCode p z v.1.2))
        (arr fun l ↦ List.ofFn (S.enc z (v.2 l))) := rfl

private theorem openingWords_value (p : Inputs S W m q r) (z : Nat)
    (j : Wide.Slot (q z)) (v : Levels.Groups.FlexTape (P z) (bits z) (m z) (q z) (H z))
    (tag : (P z).PK) (b : Bool) (i : Nat) (recipient : (P z).PK) :
    openingWords (m z) (q z) j.val (p.tagged.code z v) (W.pk z tag) b i (W.pk z recipient) =
      (publicCode W z (Function.update (Derived.tags (scene v)) j tag),
        publicCode W z fun u : User (m z) ↦
          if b && decide (u.val+1 = i) then recipient else initial (scene v) u) := by
  simp only [openingWords,tagged_code,left_pair,right_pair,
    reserve_value,tagTable_value,scene]
  apply Prod.ext
  · unfold writeTab publicCode
    apply tab_eq
    intro l
    by_cases eq : l = j
    · subst l
      rw [ite_eq_left rfl,Function.update_self]
    rw [ite_eq_right (mt Fin.ext eq),get_arr,Function.update_of_ne eq]
  · apply tab_eq
    intro u
    have key : left (get (namesCode S W z v.1.1.2.1.1.1) u.val) =
        W.pk z (initial v.1.1.2.1.1.1 u) := by
      rw [← init_id (H z) (q z) u,namesCode,get_arr,Equiv.symm_apply_apply,pairCode,left_pair]
      rfl
    rw [key,apply_ite (W.pk z)]

private theorem tag_value (p : Inputs S W m q r) (z : Nat)
    (v : Levels.Groups.FlexTape (P z) (bits z) (m z) (q z) (H z)) :
    left (left (left (left (left (p.tagged.code z v))))) = W.pk z v.1.1.1.1.1 := by
  simp only [tagged_code,left_pair]

private theorem recipient_value (S : Setup P bits) (W : Wire P) (z : Nat)
    (y : OneKey.Meter.Input (P z)) :
    right (left (Wire.keyInput S W frame z y)) = W.pk z y.recipient := by
  simp only [Wire.keyInput,left,right,unpair_frame]

private theorem peer_value (p : Inputs S W m q r) (z : Nat)
    (t : KeyTape (P z) (bits z) (m z) (q z) (H z)) (y : OneKey.Meter.Input (P z)) :
    (if t.2.1 = 0 then W.pk z y.recipient else
      left (get ((p.pairs.vector (unary_add' p.size.size (.const 1))).code z t.2.2.2.1.2) 0)) =
      W.pk z (OneKey.Meter.peer t.2.1 t.2.2 y 0) := by
  let n := sizes m q H z
  change (if t.2.1 = 0 then W.pk z y.recipient else
    left (get (arr (fun j : Fin (n+1) ↦ pairCode S W z (t.2.2.2.1.2 j)))
      (0 : Fin (n+1)).val)) = _
  rw [get_arr,pairCode,left_pair,OneKey.Meter.peer,apply_ite (W.pk z)]
  simp only [Fin.val_zero,eq_comm]

private theorem pos_value {n : Nat → Nat} (hn : ComputableInPolyTime n encUnary encUnary)
    (z i : Nat) : ofBits ((Source.position hn).code z i) = i := Decoder.nat.decode_enc i

theorem openKey_value {Q : Nat → Nat} (p : Inputs S W m q r)
    (a : ComputableInPolyTime Q encUnary encNat) (b : Bool) (z : Nat) (j : Wide.Slot (q z))
    (t : KeyTape (P z) (bits z) (m z) (q z) (H z)) (y : OneKey.Meter.Input (P z)) :
    openKey m q b (((z,j.val),Wire.keyInput S W frame z y),(keySource p a).code z t) =
      (publicCode W z (Function.update (Derived.tags (scene t.2.2.1)) j
        (OneKey.Meter.peer t.2.1 t.2.2 y 0)),publicCode W z (Menu.publicKeys t.2.2.1 t.2.1 y b)) := by
  simp only [openKey,keySource,Inputs.shared,both_code,left_pair,right_pair,pos_value,
    recipient_value,peer_value]
  exact openingWords_value p z j t.2.2.1 _ b t.2.1 y.recipient

theorem openEnc_value {Q : Nat → Nat} (p : Inputs S W m q r)
    (a : ComputableInPolyTime Q encUnary encNat) (z : Nat) (j : Wide.Slot (q z))
    (t : EncTape (P z) (bits z) (m z) (q z) (H z)) :
    let v := t.2.2.1.1
    openEnc m q ((z,j.val),(encSource p a).code z t) =
      (publicCode W z (Function.update (Derived.tags (scene v)) j v.1.1.1.1.1),
        publicCode W z (initial (scene v))) := by
  let w := t.2.2
  let peers := arr fun l ↦ pairCode S W z (w.1.2.2 l)
  let tape := pair (pair (p.tagged.code z w.1.1) (pair (W.pk z w.1.2.1) peers))
    (extraCode p z w.2)
  change openEnc m q ((z,j.val),pair (pair (encNat t.1.1) (encNat t.1.2))
    (pair (encNat t.2.1) tape)) = _
  simp only [openEnc,tape,left_pair,right_pair,tag_value]
  exact openingWords_value p z j w.1.1 w.1.1.1.1.1.1.1 false 0 w.1.1.1.1.1.1.1

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
