module

public import Proofs.BeeKEM.PPT.Frontier.Desk

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle.RandomBits (number)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def namesCode (S : Setup P bits) (W : Wire P) (z : Nat) {M Q h : Nat}
    (d : Draw (P z) M Q h) : Word :=
  arr fun j : Wide.Index M Q h ↦ pairCode S W z (d.1 ((Wide.code M Q h).symm j))

def tapesCode (p : Inputs S W m q r) (z : Nat) {M Q h : Nat}
    (d : Draw (P z) M Q h) : Word :=
  arr fun s : Wide.Slot Q ↦
    pair (pair (W.pk z (Derived.tags d s)) (pairCode S W z (Wide.root d s)))
      (arr fun l : Fin h ↦ extraCode p z ((d.2 s).2 l))

def gridCode {n Q h : Nat} (a : Plain.Grid n Q h) : Word :=
  arr fun s ↦ arr fun l ↦ List.ofFn (a s l)

theorem reserve_value (p : Inputs S W m q r) (z : Nat)
    (t : Plain.Tapes P bits m q (Varying.height q) z) :
    p.reserve.code z t =
      pair (pair (pair (pair (namesCode S W z t.1.1.1) (tapesCode p z t.1.1.1))
        (arr fun j ↦ List.ofFn (t.1.1.2 ((number (q z+1)).symm j))))
        (List.ofFn t.1.2)) (gridCode t.2) := by
  rfl

def tagTable (rows : Word) : Word :=
  tab (len rows) fun s ↦ left (left (get rows s))

theorem tagTable_value (p : Inputs S W m q r) (z : Nat) {M Q h : Nat}
    (d : Draw (P z) M Q h) :
    tagTable (tapesCode p z d) = publicCode W z (Derived.tags d) := by
  rw [tagTable, tapesCode, len_arr, publicCode]
  apply tab_eq
  intro i
  rw [get_arr, left_pair, left_pair]

theorem tagTable_time : ComputableInPolyTime tagTable encBits encBits := by
  exact tab_time (f := fun w i ↦ left (left (get w i))) (len_time id')
    (left_time (left_time (get_time (ComputableInPolyTime.fst encBits encUnary)
      (ComputableInPolyTime.snd encBits encUnary))))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
