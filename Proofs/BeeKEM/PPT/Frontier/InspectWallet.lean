module

public import Proofs.BeeKEM.PPT.Frontier.InspectLog
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

variable {M : Nat}

def implies (a b : Bool) : Bool := !a || b

theorem implies_iff (a b : Bool) : implies a b = true ↔ (a = true → b = true) := by
  cases a <;> simp [implies]

@[fun_prop] theorem implies_time {a b : A → Bool} (ha : ComputableInPolyTime a enc encBool)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x ↦ implies (a x) (b x)) enc encBool :=
  bool_or' (bool_not.comp ha) hb

def afterJoins (log v : Word) (x i : Nat) : Bool :=
  decide (0 < i) && (viewRead v).all fun j ↦ implies (hasJoin log x j) (decide (j < i))

def rotationsSinceJoin (log v : Word) (x : Nat) : Nat :=
  ((viewRead v).filter fun i ↦ afterJoins log v x i && hasUpgrade log x i).length

def issuesSince (log v : Word) (x i : Nat) : Nat :=
  ((viewRead v).filter fun j ↦
    (hasJoin log x j || hasUpgrade log x j) && decide (i < j)).length

def walletAt (q k : Nat) (log : Word) (a : MaskCode) (x : Nat) (v : Word) : Bool :=
  implies (readBit a.1 x) (decide (k ≤ rotationsSinceJoin log v x)) &&
    allBelow (q+1) fun i ↦
      implies (readBit a.2 i) (implies (inView v (i+1))
        (implies (hasUpgrade log x (i+1)) (decide (k ≤ issuesSince log v x (i+1)))))

def walletOK (q k : Nat) (log : Word) (a : MaskCode) : Bool :=
  allLeak log (walletAt q k log a)

section Correct
variable (qs : List (Query (User M))) (s : View) (x : User M)

theorem afterJoins_iff (i : Nat) :
    afterJoins (logCode qs) (viewCode s) x.val i = true ↔ Scan.lastAdd qs s x < i := by
  by_cases pos : 0 < i
  · simp only [afterJoins, pos, decide_true, Bool.true_and, viewRead_value, List.all_eq_true,
      Finset.mem_sort, implies_iff, hasJoin_iff, decide_eq_true_eq, Scan.lastAdd_lt pos]
    exact ⟨fun h j hj u added ↦ h j hj ⟨u,added⟩,
      fun h j hj ⟨u,added⟩ ↦ h j hj u added⟩
  · have zero : i = 0 := by omega
    simp [afterJoins, zero]

theorem rotationsSinceJoin_value :
    rotationsSinceJoin (logCode qs) (viewCode s) x.val =
      Scan.later qs s x (Scan.lastAdd qs s x) := by
  rw [rotationsSinceJoin, viewRead_value, Scan.later, ← Finset.length_sort (r := (· ≤ ·))]
  congr 1
  apply filter_sorted_view
  intro i
  rw [Finset.mem_filter, Bool.and_eq_true, afterJoins_iff, hasUpgrade_iff, Scan.mem_updates]

theorem issuesSince_value (i : Nat) :
    issuesSince (logCode qs) (viewCode s) x.val i = Scan.issuedAfter qs s x i := by
  rw [issuesSince, viewRead_value, Scan.issuedAfter, ← Finset.length_sort (r := (· ≤ ·))]
  congr 1
  apply filter_sorted_view
  intro j
  rw [Finset.mem_filter, Scan.mem_personalEvents, Bool.and_eq_true, Bool.or_eq_true,
    hasJoin_iff, hasUpgrade_iff, decide_eq_true_eq, and_assoc]

theorem walletOK_iff (k : Nat) (R : Mask M Q) :
    walletOK Q k (logCode qs) (maskBits R) = true ↔ R.OutsideWallet qs k := by
  rw [walletOK, allLeak_iff, Mask.OutsideWallet]
  simp only [walletAt, Bool.and_eq_true, implies_iff, maskBits, readBit_ofFn, allBelow_iff,
    rotationsSinceJoin_value, issuesSince_value, decide_eq_true_eq, inView_iff, hasUpgrade_iff]

end Correct

section Time
variable {log v : A → Word} {x i q k : A → Nat} {a : A → MaskCode}

@[fun_prop] theorem afterJoins_time (hl : ComputableInPolyTime log enc encBits)
    (hv : ComputableInPolyTime v enc encBits) (hx : ComputableInPolyTime x enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ afterJoins (log a) (v a) (x a) (i a)) enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have ok := implies_time (hasJoin_time (hl.comp par) (hx.comp par) j) (unary_lt' j (hi.comp par))
  exact bool_and' (unary_lt' (.const 0) hi) (allWith ok id' (viewRead_time hv))

@[fun_prop] theorem rotationsSinceJoin_time (hl : ComputableInPolyTime log enc encBits)
    (hv : ComputableInPolyTime v enc encBits) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ rotationsSinceJoin (log a) (v a) (x a)) enc encUnary := by
  have par := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have prev := afterJoins_time (hl.comp par) (hv.comp par) (hx.comp par) i
  have ok := bool_and' prev (hasUpgrade_time (hl.comp par) (hx.comp par) i)
  exact length_list' (filterWith ok id' (viewRead_time hv))

@[fun_prop] theorem issuesSince_time (hl : ComputableInPolyTime log enc encBits)
    (hv : ComputableInPolyTime v enc encBits) (hx : ComputableInPolyTime x enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ issuesSince (log a) (v a) (x a) (i a)) enc encUnary := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have born := hasJoin_time (hl.comp par) (hx.comp par) j
  have later := hasUpgrade_time (hl.comp par) (hx.comp par) j
  have ok := bool_and' (bool_or' born later) (unary_lt' (hi.comp par) j)
  exact length_list' (filterWith ok id' (viewRead_time hv))

@[fun_prop] theorem walletAt_time (hq : ComputableInPolyTime q enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hl : ComputableInPolyTime log enc encBits)
    (ha : ComputableInPolyTime a enc maskEncoding) (hx : ComputableInPolyTime x enc encUnary)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun t ↦ walletAt (q t) (k t) (log t) (a t) (x t) (v t)) enc encBool := by
  unfold walletAt
  refine bool_and' (implies_time (readBit_time.comp (ha.fst'.prod hx))
    (unary_le' hk (rotationsSinceJoin_time hl hv hx))) ?_
  refine allBelow_time (unary_add' hq (.const 1)) ?_
  have par := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have j := unary_add' i (.const 1)
  have known := readBit_time.comp ((ha.snd'.comp par).prod i)
  have seen := inView_time (hv.comp par) j
  have renew := hasUpgrade_time (hl.comp par) (hx.comp par) j
  have issued := issuesSince_time (hl.comp par) (hv.comp par) (hx.comp par) j
  exact implies_time known (implies_time seen (implies_time renew (unary_le' (hk.comp par) issued)))

@[fun_prop] theorem walletOK_time (hq : ComputableInPolyTime q enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hl : ComputableInPolyTime log enc encBits)
    (ha : ComputableInPolyTime a enc maskEncoding) :
    ComputableInPolyTime (fun t ↦ walletOK (q t) (k t) (log t) (a t)) enc encBool := by
  have w := ComputableInPolyTime.fst (encProd enc encUnary) encBits
  have root := (ComputableInPolyTime.fst enc encUnary).comp w
  have x := (ComputableInPolyTime.snd enc encUnary).comp w
  have v := ComputableInPolyTime.snd (encProd enc encUnary) encBits
  exact allLeak_time (p := fun t ↦ walletAt (q t) (k t) (log t) (a t)) hl
    (walletAt_time (hq.comp root) (hk.comp root) (hl.comp root) (ha.comp root) x v)

end Time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
