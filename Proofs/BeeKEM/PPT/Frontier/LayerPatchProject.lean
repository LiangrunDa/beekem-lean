module

public import Proofs.BeeKEM.PPT.Frontier.LayerPatchBox

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def layerKeptBoxes (xs : List (Bool × Word)) : List Word :=
  (xs.filter Prod.fst).map Prod.snd

theorem layerKeptBoxes_eq (xs : List (Bool × Word)) :
    layerKeptBoxes xs = xs.filterMap layerTakeBox := by
  unfold layerKeptBoxes
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨b,w⟩
    cases b <;> simp [layerTakeBox, ih]

def layerProject (alg : Local) (box : Seal) (z M Q h : Nat) (a : ProfileCode) (j l : Nat)
    (names rows table ps v : Word) : Word :=
  let boxes := (list ps).map (layerBox alg box z M Q h a j l names rows table v)
  pair (left v) (pair (left (right v)) (encList encBits (layerKeptBoxes boxes)))

theorem layerProject_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat) {M Q h : Nat}
    (R : Levels.Profile M Q) (hh : 0 < h) (j : Wide.Slot Q)
    (T : Wide.Table (P z) M Q h) (x : Draw (P z) M Q h) (l : Fin h)
    (ps : List (P z).PK) (v : Version (P z)) :
    layerProject p.program b.encrypt z M Q h (profileCode R) j.val l.val
      (namesCode S W z x) (tapesCode p z x) (publicCode W z (Wide.allKeys T))
      (encList encBits (ps.map (W.pk z))) (versionCode W z v) =
      versionCode W z (Levels.project R hh j T x l ps v) := by
  have read : list (encList encBits (ps.map (W.pk z))) = ps.map (W.pk z) :=
    (Decoder.list Decoder.bits).decode_enc _
  have labels : layerKeptBoxes ((ps.map (W.pk z)).map
      (layerBox p.program b.encrypt z M Q h (profileCode R) j.val l.val (namesCode S W z x)
        (tapesCode p z x) (publicCode W z (Wide.allKeys T)) (versionCode W z v))) =
      (ps.filterMap (Levels.projectBox R hh j T x l v)).map
        (fun b ↦ pair (W.pk z b.1) (W.ct z b.2)) := by
    rw [layerKeptBoxes_eq, List.filterMap_map, List.filterMap_map, List.map_filterMap]
    apply congrArg (fun f ↦ ps.filterMap f)
    funext pk
    exact layerBox_value p b z R hh j T x l v pk
  simp only [layerProject, read, labels]
  simp only [versionCode, left_pair, right_pair, Levels.project]

variable {A : Type} {enc : A ↪ Word} {alg : Local} {box : Seal}
    {z M Q h j l : A → Nat} {a : A → ProfileCode} {names rows table ps v : A → Word}

@[fun_prop] theorem layerProject_time (time : LocalTime alg) (fast : SealTime box)
    (hz : ComputableInPolyTime z enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc profileEncoding) (hj : ComputableInPolyTime j enc encUnary)
    (hl : ComputableInPolyTime l enc encUnary)
    (hnames : ComputableInPolyTime names enc encBits) (hrows : ComputableInPolyTime rows enc encBits)
    (htable : ComputableInPolyTime table enc encBits)
    (hps : ComputableInPolyTime ps enc encBits) (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun x ↦ layerProject alg box (z x) (M x) (Q x) (h x) (a x)
      (j x) (l x) (names x) (rows x) (table x) (ps x) (v x)) enc encBits := by
  have keys := (Decoder.list Decoder.bits).computableInPolyTime.comp hps
  have base := ComputableInPolyTime.fst enc encBits
  have pk := ComputableInPolyTime.snd enc encBits
  have row := layerBox_time time fast (hz.comp base) (hM.comp base) (hQ.comp base) (hh.comp base)
    (ha.comp base) (hj.comp base) (hl.comp base) (hnames.comp base) (hrows.comp base)
    (htable.comp base) (hv.comp base) pk
  have boxes := mapWith row id' keys
  have entry := ComputableInPolyTime.snd enc (encProd encBool encBits)
  have labels := mapWith entry.snd' id' (filterWith entry.fst' id' boxes)
  exact pair_time (left_time hv) (pair_time (left_time (right_time hv))
    (labels.of_enc_eq fun _ ↦ rfl))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
