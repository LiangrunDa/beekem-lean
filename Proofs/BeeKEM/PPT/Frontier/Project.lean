module

public import Proofs.BeeKEM.PPT.Frontier.Recipient
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select

def routedCts (boxes : Word) (rows : List Nat) : List Word :=
  (rows.filter fun i ↦ decide (i < len boxes)).map fun i ↦ right (get boxes i)

def projectKey (M Q h : Nat) (a : MaskCode) (j : Nat) (table ps v : Word) : Word :=
  let keys := list ps
  let rows := keys.map (routeKey M Q h a j table)
  let cts := routedCts (right (right v)) rows
  let labels := (keys.zip cts).map fun b ↦ pair b.1 b.2
  pair (left v) (pair (left (right v)) (encList encBits labels))

variable {P : Nat → Suite}

theorem routedCts_value (W : Wire P) (z : Nat) {N : Nat} (rows : List (Fin N))
    (bs : List ((P z).PK × (P z).CT)) :
    routedCts (encList encBits (bs.map fun b ↦ pair (W.pk z b.1) (W.ct z b.2)))
      (rows.map Fin.val) =
      ((rows.filterMap fun j ↦ bs[j.val]?).map Prod.snd).map (W.ct z) := by
  have read (l : List Word) : list (encList encBits l) = l :=
    (Decoder.list Decoder.bits).decode_enc _
  simp only [routedCts, len, get, read, List.length_map]
  induction rows with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.filter_cons, List.filterMap_cons]
    by_cases hit : i.val < bs.length
    · simp only [decide_eq_true hit, ite_true, List.map_cons, List.getElem?_eq_getElem hit, ih]
      rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hit), List.getElem_map,
        right_pair]
    · simp only [decide_eq_false hit, Bool.false_eq_true, ite_false,
        List.getElem?_eq_none (Nat.le_of_not_gt hit), ih]

theorem projectKey_value (W : Wire P) (z : Nat) {M Q h : Nat} (R : Mask M Q) (hh : 0 < h)
    (j : Wide.Slot Q) (T : Wide.Table (P z) M Q h) (ps : List (P z).PK) (v : Version (P z)) :
    projectKey M Q h (maskBits R) j.val (publicCode W z (Wide.allKeys T))
      (encList encBits (ps.map (W.pk z))) (versionCode W z v) =
      versionCode W z (Wide.Select.project R hh j T ps v) := by
  have read : list (encList encBits (ps.map (W.pk z))) = ps.map (W.pk z) :=
    (Decoder.list Decoder.bits).decode_enc _
  have rows : (ps.map (W.pk z)).map
      (routeKey M Q h (maskBits R) j.val (publicCode W z (Wide.allKeys T))) =
      (ps.map (Wide.Select.route R hh j T)).map Fin.val := by
    simp only [List.map_map, Function.comp_def, routeKey_value W z R hh j T]
  simp only [projectKey, read, rows, versionCode, right_pair, left_pair]
  rw [routedCts_value, List.zip_map, List.map_map]
  rfl

variable {A : Type} {enc : A ↪ Word}

@[fun_prop] theorem routedCts_time {boxes : A → Word} {rows : A → List Nat}
    (hb : ComputableInPolyTime boxes enc encBits)
    (hr : ComputableInPolyTime rows enc (encList encUnary)) :
    ComputableInPolyTime (fun x ↦ routedCts (boxes x) (rows x)) enc (encList encBits) := by
  have base := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have valid := filterWith (unary_lt' i ((len_time hb).comp base)) id' hr
  exact mapWith (right_time (get_time (hb.comp base) i)) id' valid

@[fun_prop] theorem projectKey_time {M Q h j : A → Nat} {a : A → MaskCode}
    {table ps v : A → Word}
    (hM : ComputableInPolyTime M enc encUnary) (hQ : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (ha : ComputableInPolyTime a enc maskEncoding)
    (hj : ComputableInPolyTime j enc encUnary) (ht : ComputableInPolyTime table enc encBits)
    (hps : ComputableInPolyTime ps enc encBits) (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime
      (fun x ↦ projectKey (M x) (Q x) (h x) (a x) (j x) (table x) (ps x) (v x)) enc encBits := by
  have keys := (Decoder.list Decoder.bits).computableInPolyTime.comp hps
  have base := ComputableInPolyTime.fst enc encBits
  have key := ComputableInPolyTime.snd enc encBits
  have route := routeKey_time (hM.comp base) (hQ.comp base) (hh.comp base) (ha.comp base)
    (hj.comp base) (ht.comp base) key
  have rows := mapWith route id' keys
  have cts := routedCts_time (right_time (right_time hv)) rows
  have labels := (ComputableInPolyTime.map frame_time).comp
    ((ComputableInPolyTime.zip encBits encBits).comp (keys.prod cts))
  exact pair_time (left_time hv) (pair_time (left_time (right_time hv))
    (labels.of_enc_eq fun _ ↦ rfl))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
