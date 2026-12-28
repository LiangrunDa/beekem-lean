module

public import Proofs.BeeKEM.PPT.Frontier.Counter

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

def flagCode (b : Bool) : Word := if b then [true] else []

def useRow (Q : Nat) (s : Finset (User M × Nat)) (u : User M) : Word :=
  tab (Q+4) fun j ↦ flagCode (decide ((u,j) ∈ s))

def usedCode (Q : Nat) (s : Finset (User M × Nat)) : Word :=
  arr fun u ↦ useRow Q s u

def emptyTable (M Q : Nat) : Word := repeatTab (M+1) (repeatTab (Q+4) [])

def readPos (Q : Nat) (c : Word) : Nat := min (Q+4) (Decoder.nat.decode c)

def usedBefore (Q : Nat) (used : Word) (u : Nat) (ctr : Word) : Bool :=
  decide (get (get used u) (readPos Q ctr) = [true])

def noteUse (M Q : Nat) (used : Word) (u : Nat) (ctr : Word) : Word :=
  writeTab (M+1) used u (writeTab (Q+4) (get used u) (readPos Q ctr) [true])

theorem emptyTable_value (M Q : Nat) :
    emptyTable M Q = usedCode (M := M) Q ∅ := by
  apply tab_eq
  intro u
  apply eq_tab
  intro j _
  simp [flagCode]

theorem readPos_value {c : Nat} (hc : c ≤ Q+3) :
    readPos Q (encNat c) = c := by
  rw [readPos, Decoder.decode_enc, min_eq_right (by omega)]

theorem usedBefore_value (s : Finset (User M × Nat)) (u : User M)
    {c : Nat} (hc : c ≤ Q+3) :
    usedBefore Q (usedCode Q s) u.val (encNat c) = decide ((u,c) ∈ s) := by
  rw [usedBefore, readPos_value hc, usedCode, get_arr, useRow, get_tab (show c < Q+4 by omega)]
  cases decide ((u,c) ∈ s) <;> rfl

theorem noteUse_value (s : Finset (User M × Nat)) (u : User M)
    {c : Nat} (hc : c ≤ Q+3) :
    noteUse M Q (usedCode Q s) u.val (encNat c) = usedCode Q (insert (u,c) s) := by
  rw [noteUse, usedCode, readPos_value hc, get_arr]
  apply tab_eq
  intro v
  simp only [get_arr, Fin.val_inj]
  by_cases e : v = u
  · subst v
    rw [ite_eq_left rfl]
    apply eq_tab
    intro i hi
    rw [useRow, get_tab hi]
    by_cases hi' : i = c
    · simp [hi',flagCode]
    simp [hi']
  rw [ite_eq_right e]
  apply eq_tab
  intro i _
  simp [e]

theorem index_bound {D : Suite} {g : Public.Group (User M) D} (le : g.rank ≤ Q+2)
    {u : User M} {c i : Nat} (hit : g.index u c = some i) : c ≤ Q+3 := by
  have sub : g.seen ⊆ Finset.range (Q+2) :=
    fun j h ↦ Finset.mem_range.mpr (seen_bound Q g le j h)
  have cap := Finset.card_le_card sub
  rw [Finset.card_range] at cap
  exact (event_limits hit).2.2.trans (Nat.succ_le_succ cap)

@[fun_prop] theorem flagCode_time {b : A → Bool}
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x ↦ flagCode (b x)) enc encBits := hb.ite (.const [true]) (.const [])

@[fun_prop] theorem emptyTable_time {m q : A → Nat}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x ↦ emptyTable (m x) (q x)) enc encBits := by
  unfold emptyTable
  fun_prop

@[fun_prop] theorem readPos_time {q : A → Nat} {c : A → Word}
    (hq : ComputableInPolyTime q enc encUnary) (hc : ComputableInPolyTime c enc encBits) :
    ComputableInPolyTime (fun x ↦ readPos (q x) (c x)) enc encUnary := binary_min_unary' (unary_add' hq (.const 4)) (Decoder.nat.computableInPolyTime.comp hc)

@[fun_prop] theorem usedBefore_time {q u : A → Nat} {used ctr : A → Word}
    (hq : ComputableInPolyTime q enc encUnary) (hused : ComputableInPolyTime used enc encBits)
    (hu : ComputableInPolyTime u enc encUnary) (hctr : ComputableInPolyTime ctr enc encBits) :
    ComputableInPolyTime (fun x ↦ usedBefore (q x) (used x) (u x) (ctr x)) enc encBool := (get_time (get_time hused hu) (readPos_time hq hctr)).decide_eq' (.const [true])

@[fun_prop] theorem noteUse_time {m q u : A → Nat} {used ctr : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hused : ComputableInPolyTime used enc encBits) (hu : ComputableInPolyTime u enc encUnary)
    (hctr : ComputableInPolyTime ctr enc encBits) :
    ComputableInPolyTime (fun x ↦ noteUse (m x) (q x) (used x) (u x) (ctr x)) enc encBits := by
  unfold noteUse
  fun_prop

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
