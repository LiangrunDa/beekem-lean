module

public import Proofs.BeeKEM.PPT.Frontier.Personal
public import Proofs.BeeKEM.PPT.Frontier.Grid

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open IdealSecret (Bits)
open Oracle.RandomBits (number)

variable {n h : Nat}

def samplesCode (t : Position.Prefix (Bits n) (Q+1)) :=
  arr fun j ↦ List.ofFn (t ((number (Q+1)).symm j))

def sampleAt (Q : Nat) (pad samples : Word) (j : Nat) : Word :=
  if j < Q+1 then get samples j else pad

def fromGrid (Q h : Nat) (pad grid : Word) (op : Nat) (t : Word) : Word :=
  let d := treeDepth t
  if 0 < op ∧ op ≤ Q+1 then get (get grid (rowSlot Q op)) (if d < h then d else 0)
  else pad

def chooseRoot (Q h limit cost : Nat) (pad samples grid : Word) (op : Nat) (t : Word) : Word :=
  if cost = 1 ∧ op-1 < limit then sampleAt Q pad samples (op-1)
  else fromGrid Q h pad grid op t

theorem sampleAt_value (pad : Bits n) (samples : Position.Prefix (Bits n) (Q+1)) (i : Nat) :
    sampleAt Q (List.ofFn pad) (samplesCode samples) i =
      List.ofFn (Position.extend samples pad i) := by
  by_cases lt : i < Q+1
  · rw [sampleAt, ite_eq_left lt, samplesCode, Position.extend, dite_eq_left (Finset.mem_range.mpr lt)]
    exact get_arr _ ⟨i,lt⟩
  rw [sampleAt, ite_eq_right lt, Position.extend, dite_eq_right (mt Finset.mem_range.mp lt)]

variable (W : Wire P) (z : Nat) (hh : 0 < h) (pad : Bits n)
    (grid : Plain.Grid n Q h) (p : Public.Root (User M) (P z))

theorem fromGrid_value :
    fromGrid Q h (List.ofFn pad) (gridCode grid) p.op (treeCode W z p.tree) =
      List.ofFn (Plain.read hh pad grid p) := by
  have lev : (if p.tree.depth < h then p.tree.depth else 0) = (FlexEnd.level hh p).val := by
    unfold FlexEnd.level
    split <;> rfl
  simp only [fromGrid, treeDepth_value, Plain.read, rowSlot_value, lev, gridCode, get_arr]
  split <;> rfl

theorem chooseRoot_value (samples : Position.Prefix (Bits n) (Q+1)) (limit cost : Nat) :
    chooseRoot Q h limit cost (List.ofFn pad) (samplesCode samples) (gridCode grid)
      p.op (treeCode W z p.tree) =
      List.ofFn (if cost = 1 ∧ p.op-1 < limit then Position.extend samples pad (p.op-1)
        else Plain.read hh pad grid p) := by
  rw [chooseRoot, sampleAt_value, fromGrid_value W z hh pad grid p]
  split <;> rfl

@[fun_prop] theorem sampleAt_time {q j : A → Nat} {pad samples : A → Word}
    (hq : ComputableInPolyTime q enc encUnary) (hpad : ComputableInPolyTime pad enc encBits)
    (hsamples : ComputableInPolyTime samples enc encBits)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun arg ↦ sampleAt (q arg) (pad arg) (samples arg) (j arg)
     ) enc encBits := by
  exact (unary_lt' hj (unary_add' hq (.const 1))).ite_decide (get_time hsamples hj) hpad

@[fun_prop] theorem fromGrid_time {q h op : A → Nat} {pad grid t : A → Word}
    (hq : ComputableInPolyTime q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hpad : ComputableInPolyTime pad enc encBits) (hgrid : ComputableInPolyTime grid enc encBits)
    (hop : ComputableInPolyTime op enc encUnary) (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun arg ↦ fromGrid (q arg) (h arg) (pad arg) (grid arg) (op arg) (t arg)
     ) enc encBits := by
  have ok := decide_and (unary_lt' (.const 0) hop) (unary_le' hop (unary_add' hq (.const 1)))
  have d := treeDepth_time ht
  have i := (unary_lt' d hh).ite_decide d (.const 0)
  exact ok.ite_decide (get_time (get_time hgrid (rowSlot_time hq hop)) i) hpad

@[fun_prop] theorem chooseRoot_time {q h limit cost op : A → Nat} {pad samples grid t : A → Word}
    (hq : ComputableInPolyTime q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hlimit : ComputableInPolyTime limit enc encUnary)
    (hcost : ComputableInPolyTime cost enc encUnary) (hpad : ComputableInPolyTime pad enc encBits)
    (hsamples : ComputableInPolyTime samples enc encBits)
    (hgrid : ComputableInPolyTime grid enc encBits) (hop : ComputableInPolyTime op enc encUnary)
    (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun arg ↦ chooseRoot (q arg) (h arg) (limit arg) (cost arg) (pad arg)
    (samples arg) (grid arg) (op arg) (t arg)) enc encBits := by
  have j := unary_sub' hop (.const 1)
  have ok := decide_and (hcost.decide_eq' (.const 1)) (unary_lt' j hlimit)
  exact ok.ite_decide (sampleAt_time hq hpad hsamples j) (fromGrid_time hq hh hpad hgrid hop ht)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
