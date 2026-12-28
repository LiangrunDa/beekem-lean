module

public import Proofs.BeeKEM.PPT.Frontier.InspectMirrorReach
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

variable {M : Nat}

open Neighborhood (Sub)

theorem leastStep (qs : List (Query (User M))) (R : Mask M Q) (i : Wide.Slot Q) :
    Sub (rosterLeast g qs i) R ↔
      R.row i = true ∧
      (∀ x, RosterInitial g qs i x → R.initial x = true) ∧
      ∀ j, RosterRow g qs i j → Sub (rosterLeast g qs j) R := by
  constructor
  · intro h
    have full := rosterLeast_rostered g qs i
    obtain ⟨init, row⟩ := full i (rosterLeast_active ..)
    refine ⟨h.2 _ (rosterLeast_active ..), fun x need ↦ h.1 x (init x need), ?_⟩
    intro j edge
    obtain ⟨a,b⟩ := rosterLeast_subset full (row j edge)
    exact ⟨fun x yes ↦ h.1 x (a _ yes), fun l yes ↦ h.2 l (b _ yes)⟩
  · rintro ⟨main,initial,steps⟩
    constructor
    · intro x marked
      obtain ⟨j,path,leaf⟩ := rosterLeast_initial.mp marked
      rcases path.cases_head with rfl | ⟨b,edge,tail⟩
      · exact initial x leaf
      exact (steps b edge).1 x (rosterLeast_initial.mpr ⟨j,tail,leaf⟩)
    · intro j marked
      rcases (rosterLeast_row.mp marked).cases_head with rfl | ⟨b,edge,tail⟩
      · exact main
      exact (steps b edge).2 j (rosterLeast_row.mpr tail)

def closeAt (m q : Nat) (dg log : Word) (a : MaskCode) (prev : Word) (i : Nat) : Bool :=
  readBit a.2 i &&
    ((allBelow (m+1) fun x ↦ implies (usesInitial m dg log (i+1) x) (readBit a.1 x)) &&
      allBelow (q+1) fun j ↦ implies (usesRow m dg log (i+1) (j+1)) (readBit prev j))

def closeStep (m q : Nat) (dg log : Word) (a : MaskCode) (prev : Word) : Word :=
  bitTab (q+1) (closeAt m q dg log a prev)

def closeRows (m q : Nat) (dg log : Word) (a : MaskCode) : Word :=
  (closeStep m q dg log a)^[q+1] []

theorem readBit_tab {n : Nat} (f : Nat → Bool) (i : Fin n) :
    readBit (bitTab n f) i.val = f i.val := by
  rw [bitTab_value (v := fun j ↦ f j.val) (fun _ ↦ rfl),readBit_ofFn]

theorem closeStep_iff (h : DagBound Q g) (qs : List (Query (User M))) (R : Mask M Q)
    (i : Wide.Slot Q) (n : Nat) (lt : i.val < n) :
    readBit ((closeStep M Q (dagCode Q g) (logCode qs) (maskBits R))^[n] []) i.val = true ↔
      Sub (rosterLeast g qs i) R := by
  induction n generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    rw [Function.iterate_succ_apply', closeStep, readBit_tab, leastStep]
    simp only [closeAt, Bool.and_eq_true, maskBits, readBit_ofFn, allBelow_iff,
      implies_iff, usesInitial_iff qs _ h, usesRow_iff qs h]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun j ↦
      imp_congr_right fun edge ↦ ?_))
    exact ih j (Nat.lt_of_lt_of_le edge.lt (Nat.le_of_lt_succ lt))

theorem closeRows_guard {L W : Nat} (D : Pack.Online M Q L) (F : Pack.Feature M Q W)
    (b : Fin L) (t : Transcript (User M)) (ok : Phase.Learning.Replayed t)
    (h : DagBound Q t.dag) (i : Wide.Slot Q) :
    readBit (closeRows M Q (dagCode Q t.dag) (logCode t.log)
      (maskBits (((D.planWith F.cut).selected b t)))) i.val =
      (Phase.Traffic.Guard.program D F).read b i (Pack.throughRow i t.log) := by
  rw [Bool.eq_iff_iff, closeRows, closeStep_iff h t.log _ i _ i.isLt]
  exact (Phase.Traffic.Guard.row_iff D F b t ok i).symm

section Time

variable {m q i : A → Nat} {dg log prev : A → Word} {a : A → MaskCode}

@[fun_prop] theorem closeAt_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) (ha : ComputableInPolyTime a enc maskEncoding)
    (hp : ComputableInPolyTime prev enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ closeAt (m x) (q x) (dg x) (log x) (a x) (prev x) (i x))
      enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have d := hd.comp par
  have l := hl.comp par
  have m' := hm.comp par
  have c := unary_add' (hi.comp par) (.const 1)
  unfold closeAt
  refine bool_and' (readBit_time.comp (ha.snd'.prod hi)) (bool_and'
    (allBelow_time (unary_add' hm (.const 1)) ?_) (allBelow_time (unary_add' hq (.const 1)) ?_))
  · exact implies_time (usesInitial_time m' d l c j) (readBit_time.comp ((ha.fst'.comp par).prod j))
  · exact implies_time (usesRow_time m' d l c (unary_add' j (.const 1)))
      (readBit_time.comp ((hp.comp par).prod j))

@[fun_prop] theorem closeStep_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) (ha : ComputableInPolyTime a enc maskEncoding)
    (hp : ComputableInPolyTime prev enc encBits) :
    ComputableInPolyTime (fun x ↦ closeStep (m x) (q x) (dg x) (log x) (a x) (prev x))
      enc encBits := by
  have par := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  unfold closeStep
  exact bitTab_time (unary_add' hq (.const 1)) (closeAt_time (hm.comp par) (hq.comp par)
    (hd.comp par) (hl.comp par) (ha.comp par) (hp.comp par) i)

@[fun_prop] theorem closeRows_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) (ha : ComputableInPolyTime a enc maskEncoding) :
    ComputableInPolyTime (fun x ↦ closeRows (m x) (q x) (dg x) (log x) (a x)) enc encBits := by
  have par := ComputableInPolyTime.fst enc encBits
  have old := ComputableInPolyTime.snd enc encBits
  have n := unary_add' hq (.const 1)
  refine iterateWith (step := fun x ↦ closeStep (m x) (q x) (dg x) (log x) (a x)) id' n
    (.const []) (closeStep_time (hm.comp par) (hq.comp par) (hd.comp par) (hl.comp par)
      (ha.comp par) old) n.polyBounded_length ?_
  intro x j _
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    rw [Function.iterate_succ_apply']
    simp [closeStep,bitTab]

end Time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
