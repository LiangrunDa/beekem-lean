module

public import Proofs.BeeKEM.PPT.Frontier.LayerPatchLocal
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def layerStored (boxes pk : Word) (i : Nat) : Bool × Word :=
  (decide (i < len boxes), pair pk (right (get boxes i)))

def layerBox (alg : Local) (box : Seal) (z M Q h : Nat) (a : ProfileCode) (j l : Nat)
    (names rows table v pk : Word) : Bool × Word :=
  let i := layerRoute M Q h a j l table pk
  if l < layerKeep a j ∧ layerMark M Q h a i = false then
    (true,pair pk (layerLocalBox alg box z M Q h j l names rows table i))
  else layerStored (right (right v)) pk i

def layerTakeBox (p : Bool × Word) : Option Word := if p.1 then some p.2 else none

theorem layerStored_value (W : Wire P) (z : Nat) (bs : List ((P z).PK × (P z).CT))
    (pk : (P z).PK) (i : Nat) :
    layerTakeBox (layerStored (encList encBits (bs.map fun b ↦ pair (W.pk z b.1) (W.ct z b.2)))
      (W.pk z pk) i) =
      (bs[i]?.map (fun b ↦ (pk,b.2))).map (fun b ↦ pair (W.pk z b.1) (W.ct z b.2)) := by
  have read (l : List Word) : list (encList encBits l) = l :=
    (Decoder.list Decoder.bits).decode_enc _
  simp only [layerTakeBox, layerStored, len, get, read, List.length_map, decide_eq_true_eq]
  by_cases hit : i < bs.length
  · rw [ite_eq_left hit, List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hit),
      List.getElem_map, right_pair, List.getElem?_eq_getElem hit]
    rfl
  · rw [ite_eq_right hit, List.getElem?_eq_none (Nat.le_of_not_gt hit)]
    rfl

theorem layerBox_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat) {M Q h : Nat}
    (R : Levels.Profile M Q) (hh : 0 < h) (j : Wide.Slot Q)
    (T : Wide.Table (P z) M Q h) (x : Draw (P z) M Q h) (l : Fin h)
    (v : Version (P z)) (pk : (P z).PK) :
    layerTakeBox (layerBox p.program b.encrypt z M Q h (profileCode R) j.val l.val
      (namesCode S W z x) (tapesCode p z x) (publicCode W z (Wide.allKeys T)) (versionCode W z v)
      (W.pk z pk)) = (Levels.projectBox R hh j T x l v pk).map
        (fun b ↦ pair (W.pk z b.1) (W.ct z b.2)) := by
  have mark (i : Wide.Index M Q h) :
      layerMark M Q h (profileCode R) i.val = R.mark ((Wide.code M Q h).symm i) := by
    simpa only [Equiv.apply_symm_apply] using layerMark_value R ((Wide.code M Q h).symm i)
  simp only [layerBox, layerRoute_value W z R hh, layerKeep_value, mark, Levels.projectBox]
  split
  · rw [layerLocalBox_value]
    rfl
  · rw [versionCode, right_pair, right_pair, layerStored_value]

variable {A : Type} {enc : A ↪ Word} {alg : Local} {box : Seal}
    {z M Q h j l : A → Nat} {a : A → ProfileCode} {names rows table ps v pk : A → Word}

@[fun_prop] theorem layerBox_time (time : LocalTime alg) (fast : SealTime box)
    (hz : ComputableInPolyTime z enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc profileEncoding) (hj : ComputableInPolyTime j enc encUnary)
    (hl : ComputableInPolyTime l enc encUnary)
    (hnames : ComputableInPolyTime names enc encBits) (hrows : ComputableInPolyTime rows enc encBits)
    (htable : ComputableInPolyTime table enc encBits)
    (hv : ComputableInPolyTime v enc encBits) (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun x ↦ layerBox alg box (z x) (M x) (Q x) (h x) (a x) (j x) (l x)
      (names x) (rows x) (table x) (v x) (pk x)) enc (encProd encBool encBits) := by
  have i := layerRoute_time hM hQ hh ha hj hl htable hpk
  have early := unary_lt' hl (layerKeep_time ha hj)
  have fresh := (layerMark_time hM hQ hh ha i).decide_eq' (.const false)
  have ct := layerLocalBox_time time fast hz hM hQ hh hj hl hnames hrows htable i
  have boxes := right_time (right_time hv)
  have stored := (unary_lt' i (len_time boxes)).prod
    (pair_time hpk (right_time (get_time boxes i)))
  exact (decide_and early fresh).ite_decide ((ComputableInPolyTime.const true).prod
    (pair_time hpk ct)) stored

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
