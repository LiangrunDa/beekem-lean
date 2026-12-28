module

public import Proofs.BeeKEM.PPT.Frontier.ScreenFinal
public import Proofs.BeeKEM.Security.SelectLevelsCompile

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {A : Type} {enc : A ↪ Word}
    {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def layerRows (M Q h j d : Nat) (names tapes old : Word) : Word :=
  tab h fun l ↦ if l < d then get old l
    else pair (get names (focusId M Q h j l)) (get (right (get tapes j)) l)

def layerPut (M Q h j d : Nat) (w : Word) : Word :=
  let tape := context w
  let draw := left (left (left tape))
  let root := right (left (get (right draw) j))
  let head := pair (pair (left (origin w)) root) (right (left (left w)))
  pair (pair head tape) (layerRows M Q h j d (left draw) (right draw) (right w))

def layerLocal (M Q h j d : Nat) (s : Word) : Word :=
  pair (layerPut M Q h j d (left s)) (right s)

def layerSide (M Q h j d : Nat) (s : Word) : Word :=
  pair (pair (layerLocal M Q h j d (left (left s))) (right (left s))) (right s)

section

variable (p : Inputs S W m q r) (z : Nat)

theorem layerRows_value {M Q h : Nat} (x : Draw (P z) M Q h) (j : Wide.Slot Q) (d : Nat)
    (old : Fin h → Batch.Pool.Local (P z) (Wide.count M Q h)) :
    layerRows M Q h j.val d (namesCode S W z x) (tapesCode p z x) (layersCode p z old) =
      layersCode p z (fun l ↦ if l.val < d then old l else Wide.cells (Wide.table x) x j l) := by
  rw [layerRows, layersCode]
  apply tab_eq
  intro l
  simp only [← focus_id M j l, namesCode, tapesCode, get_arr, right_pair,
    Equiv.symm_apply_apply]
  split <;> rfl

private theorem layerRoot_value {M Q h : Nat} (x : Draw (P z) M Q h) (j : Wide.Slot Q) :
    right (left (get (tapesCode p z x) j.val)) = pairCode S W z (Wide.root x j) := by
  rw [tapesCode, get_arr, left_pair, right_pair]

variable (M : Levels.Profile (m z) (q z)) (j : Wide.Slot (q z))

local notation "H" => Varying.height q z
local notation "N" => Wide.count (m z) (q z) H
local notation "X" => Plain.Tapes P bits m q (Varying.height q) z

theorem layerPut_value (s : Batch.Pool.Private (P z) X (bits z) H N) :
    layerPut (m z) (q z) H j.val (M.keep j) (store p z (p.reserve.code z) s) =
      store p z (p.reserve.code z) ((Levels.rowSource M j).put s) := by
  simp only [layerPut, context, origin, store, left_pair, right_pair, reserve_value,
    layerRoot_value, layerRows_value]
  rfl

theorem layerSeeds_value (s : Raw.Private (P z) X (bits z) H N) :
    layerLocal (m z) (q z) H j.val (M.keep j) (seeds p z (p.reserve.code z) s) =
      seeds p z (p.reserve.code z) ((Levels.rowSource M j).localTape s) := by
  simp only [layerLocal, seeds, left_pair, right_pair, layerPut_value p z M j]
  rfl

theorem layerTags_value (s : Flex.Private (P z) X (bits z) H N) :
    layerLocal (m z) (q z) H j.val (M.keep j) (tags p z (p.reserve.code z) s) =
      tags p z (p.reserve.code z) ((Levels.rowSource M j).localTape s) := by
  simp only [layerLocal, tags, left_pair, right_pair, layerPut_value p z M j]
  rfl

theorem layerSide_value (s : Raw.Side (P z) X (bits z) H N) :
    layerSide (m z) (q z) H j.val (M.keep j) (exposed p z (p.reserve.code z) s) =
      exposed p z (p.reserve.code z) ((Levels.rowSource M j).side s) := by
  simp only [layerSide, layerLocal, exposed, left_pair, right_pair, layerPut_value p z M j]
  rfl

end

variable {M Q h j d : A → Nat} {w s names tapes old : A → Word}

@[fun_prop] theorem layerRows_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hn : ComputableInPolyTime names enc encBits) (ht : ComputableInPolyTime tapes enc encBits)
    (ho : ComputableInPolyTime old enc encBits) :
    ComputableInPolyTime (fun a ↦ layerRows (M a) (Q a) (h a) (j a) (d a)
      (names a) (tapes a) (old a)) enc encBits := by
  unfold layerRows
  apply tab_time hh
  have base := ComputableInPolyTime.fst enc encUnary
  have l := ComputableInPolyTime.snd enc encUnary
  have addr := focusId_time (hM.comp base) (hQ.comp base) (hh.comp base) (hj.comp base) l
  have key := get_time (hn.comp base) addr
  have extra := get_time ((right_time (get_time ht hj)).comp base) l
  exact (unary_lt' l (hd.comp base)).ite_decide (get_time (ho.comp base) l) (pair_time key extra)

@[fun_prop] theorem layerPut_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a ↦ layerPut (M a) (Q a) (h a) (j a) (d a) (w a)) enc encBits := by
  have tape := right_time (left_time hw)
  have draw := left_time (left_time (left_time tape))
  have root := right_time (left_time (get_time (right_time draw) hj))
  have init := left_time (left_time hw)
  have head := pair_time (pair_time (left_time (left_time init)) root) (right_time init)
  exact pair_time (pair_time head tape)
    (layerRows_time hM hQ hh hj hd (left_time draw) (right_time draw) (right_time hw))

@[fun_prop] theorem layerLocal_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun a ↦ layerLocal (M a) (Q a) (h a) (j a) (d a) (s a)) enc encBits :=
  pair_time (layerPut_time hM hQ hh hj hd (left_time hs)) (right_time hs)

@[fun_prop] theorem layerSide_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun a ↦ layerSide (M a) (Q a) (h a) (j a) (d a) (s a)) enc encBits :=
  pair_time (pair_time (layerLocal_time hM hQ hh hj hd (left_time (left_time hs)))
    (right_time (left_time hs))) (right_time hs)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
