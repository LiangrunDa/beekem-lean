module

public import Proofs.BeeKEM.PPT.Frontier.FocusSecurity
public import Proofs.BeeKEM.PPT.Frontier.FairForced

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Neighborhood (Coord value Sub)
open Pack (Labeling)

variable {A : Type} {enc : A ↪ Word} {M Q : Nat}

def flatMask (M Q : Nat) (f : Nat → Bool) : MaskCode :=
  (bitTab (M+1) f,bitTab (Q+1) fun j ↦ f (M+1+j))

theorem flatMask_value (M Q : Nat) (f : Nat → Bool) :
    flatMask M Q f = maskBits (FairRows.flags M Q (fun j ↦ f j.val)) :=
  Prod.ext (bitTab_value (fun _ ↦ rfl)) (bitTab_value (fun _ ↦ rfl))

def coverBy (M Q : Nat) (dg log : Word) (a : MaskCode) : Bool :=
  targetsOK Q log (a.1,closeRows M Q dg log a)

theorem coverBy_iff (t : Transcript (User M)) (h : DagBound Q t.dag) (R : Mask M Q) :
    coverBy M Q (dagCode Q t.dag) (logCode t.log) (maskBits R) = true ↔
      Sub (Common.least Q (Common.all M) t) R := by
  simp only [coverBy, targetsOK, allBelow_iff, implies_iff, targeted_iff, closeRows]
  constructor
  · intro all
    have each (i : Wide.Slot Q) (hit : Targets (Common.all M) t.log i) :
        Sub (rosterLeast t.dag t.log i) R :=
      (closeStep_iff h t.log R i _ i.isLt).mp (all i hit)
    constructor
    · intro x need
      obtain ⟨i,hit,leaf⟩ := Common.least_initial.mp need
      exact (each i hit).1 x (rosterLeast_initial.mpr leaf)
    · intro j need
      obtain ⟨i,hit,path⟩ := Common.least_row.mp need
      exact (each i hit).2 j (rosterLeast_row.mpr path)
  · intro sub i hit
    apply (closeStep_iff h t.log R i _ i.isLt).mpr
    exact ⟨fun x need ↦ sub.1 x (Common.least_initial.mpr ⟨i,hit,rosterLeast_initial.mp need⟩),
      fun j need ↦ sub.2 j (Common.least_row.mpr ⟨i,hit,rosterLeast_row.mp need⟩)⟩

theorem sub_except_iff (R : Mask M Q) (c : Coord M Q) :
    Sub R (FairRows.flags M Q (fun j ↦ decide (j.val ≠ (finSumFinEquiv c).val))) ↔
      value R c ≠ true := by
  constructor
  · intro sub mark
    have on := sub.atCoord c mark
    rw [FairRows.value_flags] at on
    exact (of_decide_eq_true on) rfl
  · intro off
    have each (d : Coord M Q) (mark : value R d = true) :
        value (FairRows.flags M Q (fun j ↦ decide (j.val ≠ (finSumFinEquiv c).val))) d = true := by
      rw [FairRows.value_flags, decide_eq_true_eq]
      intro same
      have eq : d = c := finSumFinEquiv.injective (Fin.ext same)
      exact off (eq ▸ mark)
    exact ⟨fun x ↦ each (.inl x),fun j ↦ each (.inr j)⟩

def needBit (M Q : Nat) (dg log : Word) (i : Nat) : Bool :=
  !coverBy M Q dg log (flatMask M Q fun j ↦ decide (j ≠ i))

theorem needBit_value (t : Transcript (User M)) (h : DagBound Q t.dag) (c : Coord M Q) :
    needBit M Q (dagCode Q t.dag) (logCode t.log) (finSumFinEquiv c).val =
      value (Common.least Q (Common.all M) t) c := by
  rw [Bool.eq_iff_iff, needBit, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, flatMask_value,
    coverBy_iff t h, sub_except_iff, ne_eq, not_not]

def leastBits (M Q : Nat) (dg log : Word) : MaskCode :=
  flatMask M Q (needBit M Q dg log)

theorem leastBits_value (t : Transcript (User M)) (h : DagBound Q t.dag) :
    leastBits M Q (dagCode Q t.dag) (logCode t.log) =
      maskBits (Common.least Q (Common.all M) t) :=
  Prod.ext (bitTab_value (fun x ↦ needBit_value t h (.inl x)))
    (bitTab_value (fun j ↦ needBit_value t h (.inr j)))

section Time

variable {m q i : A → Nat} {dg log : A → Word} {a : A → MaskCode}

@[fun_prop] theorem flatMask_time {f : A → Nat → Bool}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hf : ComputableInPolyTime (fun x : A × Nat ↦ f x.1 x.2) (encProd enc encUnary) encBool) :
    ComputableInPolyTime (fun x ↦ flatMask (m x) (q x) (f x)) enc maskEncoding := by
  have par := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have offset := unary_add' hm (.const 1)
  have row := hf.comp (par.prod (unary_add' (offset.comp par) i))
  unfold flatMask
  exact (bitTab_time offset hf).prod (bitTab_time (unary_add' hq (.const 1)) row)

@[fun_prop] theorem coverBy_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) (ha : ComputableInPolyTime a enc maskEncoding) :
    ComputableInPolyTime (fun x ↦ coverBy (m x) (q x) (dg x) (log x) (a x)) enc encBool :=
  targetsOK_time hq hl (ha.fst'.prod (closeRows_time hm hq hd hl ha))

@[fun_prop] theorem needBit_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ needBit (m x) (q x) (dg x) (log x) (i x)) enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  unfold needBit
  exact bool_not.comp (coverBy_time hm hq hd hl
    (flatMask_time (f := fun x j ↦ decide (j ≠ i x)) hm hq (j.decide_ne (hi.comp par))))

@[fun_prop] theorem leastBits_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) :
    ComputableInPolyTime (fun x ↦ leastBits (m x) (q x) (dg x) (log x)) enc maskEncoding := by
  have par := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  unfold leastBits
  exact flatMask_time hm hq
    (needBit_time (hm.comp par) (hq.comp par) (hd.comp par) (hl.comp par) i)

end Time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
