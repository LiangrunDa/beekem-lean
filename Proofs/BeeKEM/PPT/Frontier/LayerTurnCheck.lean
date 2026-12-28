module

public import Proofs.BeeKEM.PPT.Frontier.LayerGuard
public import Proofs.BeeKEM.PPT.Frontier.LayerPatchCheck
public import Proofs.BeeKEM.PPT.Frontier.Turn
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open TreeStack (bits_list)

def checkLayer (M Q h : Nat) (a : ProfileCode) (op l : Nat) (table layer : Word) :=
  (list (right (right layer))).all fun b ↦ layerEligible M Q h a op l table (left b)

def checkUpdate (M Q h : Nat) (a : ProfileCode) (cache : Word) (op : Nat) (path : Word) :=
  let vs := encList encBits (list (right path)).reverse
  allBelow (len vs) fun l ↦ checkLayer M Q h a op l (left cache) (get vs l)

section
variable {P : Nat → Suite} (W : Wire P) (z : Nat) {M Q h : Nat} (R : Levels.Profile M Q)

theorem checkLayer_value (op l : Nat) (T : Wide.Table (P z) M Q h) (v : Version (P z)) :
    checkLayer M Q h (profileCode R) op l (publicCode W z (Wide.allKeys T)) (versionCode W z v) =
      (v.boxes.map Prod.fst).all (Levels.check R T op l) := by
  simp only [checkLayer, versionCode, right_pair, bits_list, List.all_map, Function.comp_def,
    left_pair, layerEligible_value]

theorem checkUpdate_value (C : Wide.Meter.Cache (P z) M Q h) (op : Nat) (path : Patch (P z)) :
    checkUpdate M Q h (profileCode R) (cacheCode W z C) op (patchCode W z path) =
      Levels.Gate.inspect (Levels.check R C.book) op path := by
  rw [Bool.eq_iff_iff, Levels.Gate.inspect_iff]
  simp only [checkUpdate, patchCode, cacheCode, left_pair, right_pair, bits_list,
    ← List.map_reverse, len, get, List.length_map, allBelow_iff]
  constructor
  · intro ok j v atLayer
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp atLayer
    have yes := ok ⟨j, hj⟩
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, checkLayer_value] at yes
    exact List.all_eq_true.mp yes
  · intro ok i
    rw [List.getD_eq_getElem _ _ (by simpa using i.isLt), List.getElem_map, checkLayer_value]
    exact List.all_eq_true.mpr (ok i.val _ (List.getElem?_eq_getElem i.isLt))

end

variable {A : Type} {enc : A ↪ Word} {M Q h op l : A → Nat} {a : A → ProfileCode}
    {table layer cache path : A → Word}

@[fun_prop] theorem checkLayer_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc profileEncoding) (hop : ComputableInPolyTime op enc encUnary)
    (hl : ComputableInPolyTime l enc encUnary) (htable : ComputableInPolyTime table enc encBits)
    (hlayer : ComputableInPolyTime layer enc encBits) :
    ComputableInPolyTime (fun x ↦ checkLayer (M x) (Q x) (h x) (a x) (op x) (l x) (table x)
      (layer x)) enc encBool := by
  have base := ComputableInPolyTime.fst enc encBits
  have b := ComputableInPolyTime.snd enc encBits
  have check := layerEligible_time (hM.comp base) (hQ.comp base) (hh.comp base) (ha.comp base)
    (hop.comp base) (hl.comp base) (htable.comp base) (left_time b)
  exact allWith check id' ((Decoder.list Decoder.bits).computableInPolyTime.comp
    (right_time (right_time hlayer)))

@[fun_prop] theorem checkUpdate_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc profileEncoding)
    (hcache : ComputableInPolyTime cache enc encBits) (hop : ComputableInPolyTime op enc encUnary)
    (hpath : ComputableInPolyTime path enc encBits) :
    ComputableInPolyTime (fun x ↦ checkUpdate (M x) (Q x) (h x) (a x) (cache x) (op x) (path x))
      enc encBool := by
  have layers := (Decoder.list Decoder.bits).computableInPolyTime.comp (right_time hpath)
  have vs : ComputableInPolyTime (fun x ↦ encList encBits (list (right (path x))).reverse)
      enc encBits := ((listReverse encBits).comp layers).of_enc_eq fun _ ↦ rfl
  have base := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  exact allBelow_time (len_time vs) (checkLayer_time (hM.comp base) (hQ.comp base)
    (hh.comp base) (ha.comp base) (hop.comp base) i ((left_time hcache).comp base)
    (get_time (vs.comp base) i))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers
