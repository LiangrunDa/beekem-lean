module

public import Proofs.BeeKEM.PPT.Frontier.LitFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def poolWord (names : Word) : Word :=
  tab (len names) fun j ↦ left (get names j)

def emptyPath (h : Nat) (tag : Word) : Word :=
  repeatTab h (pair tag (pair tag (encList encBits [])))

def firstExtras (h : Nat) (row : Word) : Word :=
  tab h fun j ↦ get (left (get (right row) j)) 0

def view (flex : Bool) (h i : Nat) (w : Word) : Word :=
  let draw := left (left (left w))
  let row := get (right draw) i
  let tag := left (left row)
  let vs := emptyPath h tag
  let out := if flex then pair tag (pair vs (firstExtras h row)) else pair vs (get (right w) i)
  pair (poolWord (left draw)) (pair w out)

section Time

variable {A : Type} {enc : A ↪ Word} {h i : A → Nat} {w : A → Word}

private theorem poolWord_time (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun y ↦ poolWord (w y)) enc encBits := by
  have a := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  exact tab_time (f := fun y l ↦ left (get (w y) l)) (len_time hw)
    (left_time (get_time (hw.comp a) j))

private theorem firstExtras_time (hh : ComputableInPolyTime h enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun y ↦ firstExtras (h y) (w y)) enc encBits := by
  have a := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  exact tab_time (f := fun y l ↦ get (left (get (right (w y)) l)) 0) hh
    (get_time (left_time (get_time ((right_time hw).comp a) j)) (.const 0))

@[fun_prop] theorem view_time (flex : Bool) (hh : ComputableInPolyTime h enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun y ↦ view flex (h y) (i y) (w y)) enc encBits := by
  have draw := left_time (left_time (left_time hw))
  have pool := poolWord_time (left_time draw)
  have row := get_time (right_time draw) hi
  have tag := left_time (left_time row)
  have path := repeatTab_time hh (pair_time tag (pair_time tag (.const (encList encBits []))))
  cases flex
  · exact pair_time pool (pair_time hw (pair_time path (get_time (right_time hw) hi)))
  · exact pair_time pool (pair_time hw (pair_time tag (pair_time path (firstExtras_time hh row))))

end Time

section Correct

variable {M Q H : Nat}

private theorem poolWord_value (S : Setup P bits) (W : Wire P) (z : Nat)
    (x : Draw (P z) M Q H) :
    poolWord (namesCode S W z x) = publicCode W z
      (fun a : Wide.Index M Q H ↦ table x ((Wide.code M Q H).symm a)) := by
  rw [poolWord, namesCode, len_arr, publicCode]
  apply tab_eq
  intro a
  rw [get_arr, pairCode, left_pair]
  rfl

private theorem emptyPath_value (W : Wire P) (z H : Nat) (tag : (P z).PK) :
    emptyPath H (W.pk z tag) = pathCode W z (fun _ : Fin H ↦ ⟨tag,tag,[]⟩) :=
  tab_eq (fun _ ↦ rfl)

private def first (M Q H : Nat) : Wide.Index M Q H :=
  ⟨0, Nat.add_pos_left (Nat.succ_pos _) _⟩

private theorem firstExtras_value (p : Inputs S W m q r) (z : Nat)
    (x : Draw (P z) M Q H) (i : Wide.Slot Q) :
    firstExtras H (get (tapesCode p z x) i.val) =
      arr (fun j : Fin H ↦ List.ofFn (S.enc z (((x.2 i).2 j).1 (first M Q H)))) := by
  rw [firstExtras, tapesCode, get_arr, right_pair]
  apply tab_eq
  intro j
  rw [get_arr, extraCode, left_pair]
  exact get_arr _ (first M Q H)

private theorem tag_value (p : Inputs S W m q r) (z : Nat)
    (x : Draw (P z) M Q H) (i : Wide.Slot Q) :
    left (left (get (tapesCode p z x) i.val)) = W.pk z (Derived.tags x i) := by
  rw [tapesCode, get_arr, left_pair, left_pair]

end Correct

theorem raw_view (p : Inputs S W m q r) (z : Nat) (i : Wide.Slot (q z))
    (s : Plain.Tapes P bits m q (Varying.height q) z) :
    let x := s.1.1.1
    let ps := fun a : Wide.Index (m z) (q z) (Varying.height q z) ↦
      table x ((Wide.code _ _ _).symm a)
    ∃ vs us, view false (Varying.height q z) i.val (p.reserve.code z s) =
      rawViewCode W z ps (p.reserve.code z s) (H := Varying.height q z) (n := bits z) vs us := by
  intro x ps
  let tag := Derived.tags x i
  refine ⟨fun _ ↦ ⟨tag,tag,[]⟩, s.2 i, ?_⟩
  simp only [view, Bool.false_eq_true, ite_false, reserve_value, left_pair, right_pair,
    poolWord_value, tag_value, emptyPath_value, gridCode, get_arr]
  rfl

theorem flex_view (p : Inputs S W m q r) (z : Nat) (i : Wide.Slot (q z))
    (s : Plain.Tapes P bits m q (Varying.height q) z) :
    let x := s.1.1.1
    let ps := fun a : Wide.Index (m z) (q z) (Varying.height q z) ↦
      table x ((Wide.code _ _ _).symm a)
    ∃ vs keys, view true (Varying.height q z) i.val (p.reserve.code z s) =
      flexViewCode S W z ps (p.reserve.code z s) (Derived.tags x i)
        (H := Varying.height q z) vs keys := by
  intro x ps
  let tag := Derived.tags x i
  refine ⟨fun _ ↦ ⟨tag,tag,[]⟩, fun j ↦ ((x.2 i).2 j).1 (first _ _ _), ?_⟩
  simp only [view, ite_true, reserve_value, left_pair, right_pair, poolWord_value, tag_value,
    emptyPath_value, firstExtras_value]
  rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training
