module

public import Proofs.BeeKEM.PPT.Frontier.InspectRoster
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

variable {M : Nat}

open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

def targeted (log : Word) (i : Nat) : Bool :=
  (someChallenge log fun j ↦ decide (j = i+1)) &&
    someUpdate log fun _ j ↦ decide (j = i+1)

theorem targeted_iff (qs : List (Query (User M))) (i : Wide.Slot Q) :
    targeted (logCode qs) i.val = true ↔ Targets (Common.all M) qs i := by
  simp [targeted, someChallenge_iff, someUpdate_iff, Targets, Common.all, IsUpdate]

def targetsOK (q : Nat) (log : Word) (a : MaskCode) : Bool :=
  allBelow (q+1) fun i ↦ implies (targeted log i) (readBit a.2 i)

theorem targetsOK_iff (qs : List (Query (User M))) (R : Mask M Q) :
    targetsOK Q (logCode qs) (maskBits R) = true ↔
      ∀ i, Targets (Common.all M) qs i → R.row i = true := by
  simp only [targetsOK, allBelow_iff, implies_iff, targeted_iff, maskBits, readBit_ofFn]

def valid (m q : Nat → Nat) (u : (CellInput × Word) × MaskCode) : Bool :=
  let z := u.1.1.1.1.1.1
  let k := u.1.1.1.1.1.2
  let dg := left u.1.2
  let log := left (right u.1.2)
  targetsOK (q z) log u.2 && (rosterOK (m z) (q z) dg log u.2 && walletOK (q z) k log u.2)

variable {m q r L : Nat → Nat}

theorem valid_iff (t : Ticket m q r L) (src : Word) (log : Transcript (User (m t.z)))
    (h : DagBound (q t.z) log.dag) (R : Mask (m t.z) (q t.z)) :
    valid m q ((t.input src, reportCode (q t.z) log), maskBits R) = true ↔
      ValidMask (Common.all (m t.z)) t.k log R := by
  simp only [valid, Ticket.input, cellInput, reportCode, left_pair, right_pair, Bool.and_eq_true,
    targetsOK_iff, rosterOK_iff log.log h, walletOK_iff, ValidMask]

@[fun_prop] theorem targeted_time {log : A → Word} {i : A → Nat}
    (hl : ComputableInPolyTime log enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ targeted (log x) (i x)) enc encBool := by
  have a := ComputableInPolyTime.fst enc encUnary
  have b := ComputableInPolyTime.fst (encProd enc encUnary) encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have k := ComputableInPolyTime.snd (encProd enc encUnary) encUnary
  have n := (unary_add' hi (.const 1)).comp a
  unfold targeted
  exact bool_and' (someChallenge_time hl (j.decide_eq' n))
    (someUpdate_time hl (k.decide_eq' (n.comp b)))

@[fun_prop] theorem targetsOK_time {n : A → Nat} {log : A → Word} {a : A → MaskCode}
    (hn : ComputableInPolyTime n enc encUnary) (hl : ComputableInPolyTime log enc encBits)
    (ha : ComputableInPolyTime a enc maskEncoding) :
    ComputableInPolyTime (fun x ↦ targetsOK (n x) (log x) (a x)) enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  unfold targetsOK
  exact allBelow_time (unary_add' hn (.const 1))
    (implies_time (targeted_time (hl.comp par) i) (readBit_time.comp ((ha.snd'.comp par).prod i)))

theorem window_time : ComputableInPolyTime (fun x : CellInput ↦ x.1.1.1.2) cellEncoding encUnary := by
  let a := encProd (encProd encUnary encUnary) encBits
  let b := encProd (encProd encUnary encUnary) encBool
  exact (ComputableInPolyTime.fst (encProd a b) encBits).fst'.fst'.snd'

theorem valid_time {P : Nat → Suite} {bits : Nat → Nat} {S : Setup P bits} (sz : Sizes S m q r) :
    ComputableInPolyTime (valid m q) (encProd logEncoding maskEncoding) encBool := by
  have par := ComputableInPolyTime.fst logEncoding maskEncoding
  have a := ComputableInPolyTime.snd logEncoding maskEncoding
  have z := Checks.sizeInput.comp par.fst'
  have k := window_time.comp par.fst'
  have dg := left_time par.snd'
  have log := left_time (right_time par.snd')
  have n := sz.queries.comp z
  exact bool_and' (targetsOK_time n log a)
    (bool_and' (rosterOK_time (sz.members.comp z) n dg log a) (walletOK_time n k log a))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
