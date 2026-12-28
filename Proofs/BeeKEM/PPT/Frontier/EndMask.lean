module

public import Proofs.BeeKEM.PPT.Frontier.EndMaskLeast

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Neighborhood (Coord value Sub)
open Pack (Labeling)

variable {A : Type} {enc : A ↪ Word} {M Q : Nat}

def canCover (M Q k : Nat) (dg log : Word) : Bool :=
  walletOK Q k log (leastBits M Q dg log)

theorem canCover_iff (k : Nat) (t : Transcript (User M)) (h : DagBound Q t.dag) :
    canCover M Q k (dagCode Q t.dag) (logCode t.log) = true ↔
      Common.clear Q (Common.all M) k t = true := by
  rw [canCover, leastBits_value t h, walletOK_iff, Common.clear, Scan.outsideWallet_iff]

def allowBit (M Q k : Nat) (log : Word) (i : Nat) : Bool :=
  walletOK Q k log (flatMask M Q fun j ↦ decide (j = i))

theorem allowBit_value (k : Nat) (t : Transcript (User M)) (c : Coord M Q) :
    allowBit M Q k (logCode t.log) (finSumFinEquiv c).val = Labeling.permitted k t c := by
  rw [Bool.eq_iff_iff, allowBit, flatMask_value, walletOK_iff, Labeling.wallet_iff_permitted]
  constructor
  · intro ok
    exact ok c (by rw [FairRows.value_flags, decide_eq_true_eq])
  · intro ok d mark
    rw [FairRows.value_flags, decide_eq_true_eq] at mark
    have eq : d = c := finSumFinEquiv.injective (Fin.ext mark)
    exact eq.symm ▸ ok

def forceBit (M Q k : Nat) (dg log : Word) (i : Nat) : Bool :=
  needBit M Q dg log i || !allowBit M Q k log i

theorem forceBit_iff (k : Nat) (t : Transcript (User M)) (h : DagBound Q t.dag)
    (i : Fin (FairRows.width M Q)) :
    forceBit M Q k (dagCode Q t.dag) (logCode t.log) i.val = true ↔ i ∈ FairRows.forced Q k t := by
  obtain ⟨c,rfl⟩ := (finSumFinEquiv (m := M+1) (n := Q+1)).surjective i
  rw [forceBit, Bool.or_eq_true, needBit_value t h, allowBit_value k t,
    Bool.not_eq_true', FairRows.mem_forced]

section Time

variable {m q k i : A → Nat} {dg log : A → Word}

@[fun_prop] theorem canCover_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hd : ComputableInPolyTime dg enc encBits) (hl : ComputableInPolyTime log enc encBits) :
    ComputableInPolyTime (fun x ↦ canCover (m x) (q x) (k x) (dg x) (log x)) enc encBool :=
  walletOK_time hq hk hl (leastBits_time hm hq hd hl)

@[fun_prop] theorem allowBit_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hl : ComputableInPolyTime log enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ allowBit (m x) (q x) (k x) (log x) (i x)) enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  exact walletOK_time hq hk hl
    (flatMask_time (f := fun x j ↦ decide (j = i x)) hm hq (j.decide_eq' (hi.comp par)))

@[fun_prop] theorem forceBit_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hd : ComputableInPolyTime dg enc encBits) (hl : ComputableInPolyTime log enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ forceBit (m x) (q x) (k x) (dg x) (log x) (i x)) enc encBool :=
  bool_or' (needBit_time hm hq hd hl hi) (bool_not.comp (allowBit_time hm hq hk hl hi))

end Time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
