module

public import Proofs.BeeKEM.PPT.Frontier.Cells

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Pack
open Pack.Keyed (Policy)

section
variable {P : Suite} {n M Q h B : Nat}
    (F : Policy.Family P M Q h B) (hh : 0 < h) (g : MapKey P n) (fill : P.SK)
    (k : Nat) (A : Derived.Tagged P n M Q) (pad : Bits n) (e : P.SK ↪ Bits n)
    (c : Bool) (j : Wide.Slot Q) (b : Bool) (i : Fin B) (v : Pack.Input P n M Q h)

def searchMask : Mask M Q :=
  Keyed.unpack ((Policy.search F hh g fill k A pad).guess j b i v (M + 1 + (Q + 1)))

def finishMask (R : Mask M Q) : Bool :=
  if R.row j then
    let T := Keyed.view R j v
    let D := F v.tags
    let r := Keyed.index i (Sum.elim R.initial R.row)
    let t := Pack.transcript R hh g fill k A pad j b v
    (if c then Mass.probe (D.design T k) (Mass.any M) r else cell (D.design T k) r).test t
  else false

private theorem active_mask (a : Neighborhood.Coord M Q → Bool) :
    Keyed.active Keyed.mask (Policy.cells F k c) k hh g fill A pad j b (Keyed.index i a) v =
      finishMask F hh g fill k A pad c j b i v (Keyed.unpack a) := by
  have eta : Sum.elim (Keyed.unpack a).initial (Keyed.unpack a).row = a := by
    funext x
    cases x <;> rfl
  simp only [Keyed.active, Policy.cells_mask, Keyed.mask, Keyed.code_index, finishMask, eta]
  split
  · rw [Pack.observe_eq, Policy.cells_mask, Keyed.mask, Keyed.code_index]
    rfl
  · rfl

theorem run_mask :
    Pack.run (Policy.locate F hh g fill k A pad e)
      (Keyed.active Keyed.mask (Policy.cells F k c) k hh g fill A pad) j b i v =
      (Pack.agrees e v.side.1.1.1 &&
        finishMask F hh g fill k A pad c j b i v (searchMask F hh g fill k A pad j b i v)) := by
  let a := (Policy.search F hh g fill k A pad).guess j b i v (M + 1 + (Q + 1))
  have solve : (Policy.locate F hh g fill k A pad e).solve j b i v =
      if Pack.agrees e v.side.1.1.1 then some (Keyed.index i a) else none := rfl
  have group : (Policy.locate F hh g fill k A pad e).group j b (Keyed.index i a) = i :=
    Keyed.group_index i a
  rw [Pack.run, solve]
  cases Pack.agrees e v.side.1.1.1 with
  | false => rfl
  | true =>
    simp only [ite_true, group, decide_true, Bool.true_and]
    exact active_mask F hh g fill k A pad c j b i v a

private theorem same_label (D : Policy P M Q h B) (T : Table P M Q h)
    (t : Transcript (User M)) (R : Mask M Q) (l : Fin B) :
    Keyed.index i (Sum.elim R.initial R.row) = D.label T l t ↔
      i = l ∧ R = (D.plan T).selected i t := by
  constructor
  · intro eq
    have idx := congrArg (Keyed.group (m := M) (q := Q) (B := B)) eq
    rw [Keyed.group_index, Policy.group_label] at idx
    subst l
    have mask := congrArg (Keyed.mask (m := M) (q := Q) (B := B)) eq
    rw [Policy.mask_label, Keyed.mask, Keyed.code_index] at mask
    exact ⟨rfl, mask⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem choice_iff (D : Policy P M Q h B) (T : Table P M Q h)
    (t : Transcript (User M)) (R : Mask M Q) :
    (D.design T k).ok t = true ∧
      (D.design T k).choose t (Keyed.index i (Sum.elim R.initial R.row)) = true ↔
      (∀ l < i, ¬ ValidMask D.use k t ((D.plan T).selected l t)) ∧
      ValidMask D.use k t ((D.plan T).selected i t) ∧ R = (D.plan T).selected i t := by
  rw [Policy.ok]
  change (∃ l, ValidMask D.use k t ((D.plan T).selected l t)) ∧
    decide (Keyed.index i (Sum.elim R.initial R.row) =
      D.label T ((D.plan T).first D.pos k D.use t) t) = true ↔ _
  rw [decide_eq_true_eq, same_label]
  constructor
  · rintro ⟨any, idx, mask⟩
    refine ⟨fun l lt yes ↦ ?_, ?_, mask⟩
    · exact lt.not_ge (idx.le.trans ((D.plan T).first_le D.pos k D.use t yes))
    · rw [idx]
      exact (D.plan T).first_valid D.pos k D.use t any
  · rintro ⟨none, yes, mask⟩
    exact ⟨⟨i,yes⟩, ((D.plan T).first_eq D.pos k D.use t yes none).symm, mask⟩

private theorem test_iff (D : Policy P M Q h B) (T : Table P M Q h)
    (t : Transcript (User M)) (r : Fin (Keyed.Size M Q B)) :
    (if c then Mass.probe (D.design T k) (Mass.any M) r else cell (D.design T k) r).test t = true ↔
      (if c then t.guess = true else Game.Accept k true t) ∧
        (D.design T k).ok t = true ∧ (D.design T k).choose t r = true := by
  cases c
  · exact (cell_iff (D.design T k) r t).trans and_assoc
  · exact (Mass.probe_iff (D.design T k) (Mass.any M) r t).trans (by
      simp only [Mass.any, and_true, and_assoc, ite_true])

theorem finishMask_iff (R : Mask M Q) :
    finishMask F hh g fill k A pad c j b i v R = true ↔
      let t := Pack.transcript R hh g fill k A pad j b v
      let D := F v.tags
      let plan := D.plan (Keyed.view R j v)
      R.row j = true ∧ (if c then t.guess = true else Game.Accept k true t) ∧
        (∀ l < i, ¬ ValidMask D.use k t (plan.selected l t)) ∧
        ValidMask D.use k t (plan.selected i t) ∧ R = plan.selected i t := by
  simp only [finishMask]
  split
  · rename_i on
    rw [test_iff k c, choice_iff]
    simp only [on, true_and]
  · rename_i off
    simp only [off, false_and, Bool.false_eq_true]

def observeMask : Bool :=
  Pack.agrees e v.side.1.1.1 &&
    finishMask F hh g fill k A pad c j b i v (searchMask F hh g fill k A pad j b i v)

theorem observeMask_iff :
    observeMask F hh g fill k A pad e c j b i v = true ↔
      let R := searchMask F hh g fill k A pad j b i v
      let t := Pack.transcript R hh g fill k A pad j b v
      let D := F v.tags
      let plan := D.plan (Keyed.view R j v)
      Pack.Agrees v.side.1.1.1 ∧ R.row j = true ∧
        (if c then t.guess = true else Game.Accept k true t) ∧
        (∀ l < i, ¬ ValidMask D.use k t (plan.selected l t)) ∧
        ValidMask D.use k t (plan.selected i t) ∧ R = plan.selected i t := by
  rw [observeMask, Bool.and_eq_true, Pack.agrees_iff, finishMask_iff]

end

open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q r L w : Nat → Nat} {σ : Nat → Type}
    (H : Book m q L w) (S : Setup P bits)
    (B : Nat → Phase.Private.Original P bits m σ r)
    (U : Nat → Phase.Private.Tagged P bits m q σ r)
    (c : Bool) (z k : Nat) (a : Fin (Phase.Private.count r z)) (i : Fin (L z))
    (s : Fin (q z + 1)) (b : Bool)
    (ps : Wide.Index (m z) (q z) (Varying.height q z) → (P z).PK)
    (side : Plain.Reserve (P z) (bits z) (m z) (q z) (Varying.height q z))
    (aux : (P z).PK) (vs : Fin (Varying.height q z) → Version (P z))

def rawTestPlayer (q : Nat → Nat) (B : Nat → Phase.Private.Original P bits m σ r)
    (c : Bool) (z k a : Nat) : Derived.Tagged (P z) (bits z) (m z) (q z) :=
  let player := Phase.player k (q z + 1) Fin.elim0 (rawPlayer q (B (clipped q z k)) a z)
  fun _ ↦ if c then Mass.track player else player

def flexTestPlayer (U : Nat → Phase.Private.Tagged P bits m q σ r)
    (c : Bool) (z k a : Nat) : Derived.Tagged (P z) (bits z) (m z) (q z) :=
  let player : Derived.Tagged (P z) (bits z) (m z) (q z) :=
    fun t ↦ Phase.player k (q z + 1) Fin.elim0 (flexPlayer (U (clipped q z k)) a z t)
  if c then Mass.tracked player else player

theorem rawCell_observe (us : Fin (Varying.height q z) → Bits (bits z)) :
    (rawCell H S B c z k a i s b).observe ps side vs us =
      observeMask (fun _ ↦ bookPolicy H P z k a.val) (Varying.positive q z) (plain (S.e z))
        (S.fill z) k (rawTestPlayer q B c z k a.val) (S.pad z) (S.e z) c s b i
        ⟨ps, side, Derived.tags side.1.1.1, vs, us⟩ := by
  simp only [rawCell, Policy.original, AllowedTargets.combine_apply]
  exact run_mask (fun _ ↦ bookPolicy H P z k a.val) (Varying.positive q z) (plain (S.e z))
    (S.fill z) k (rawTestPlayer q B c z k a.val) (S.pad z) (S.e z) c s b i
    ⟨ps, side, Derived.tags side.1.1.1, vs, us⟩

theorem flexCell_observe (keys : Fin (Varying.height q z) → (P z).DK) :
    (flexCell H S U c z k a i s b).observe ps side aux vs keys =
      observeMask (fun _ ↦ bookPolicy H P z k a.val) (Varying.positive q z) (derived (S.enc z))
        (S.fill z) k (flexTestPlayer U c z k a.val) (S.pad z) (S.e z) c s b i
        ⟨ps, side, Function.update (Derived.tags side.1.1.1) s aux, vs, S.enc z ∘ keys⟩ := by
  simp only [flexCell, Policy.exported, AllowedTargets.combine_apply]
  exact run_mask (fun _ ↦ bookPolicy H P z k a.val) (Varying.positive q z) (derived (S.enc z))
    (S.fill z) k (flexTestPlayer U c z k a.val) (S.pad z) (S.e z) c s b i
    ⟨ps, side, Function.update (Derived.tags side.1.1.1) s aux, vs, S.enc z ∘ keys⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
