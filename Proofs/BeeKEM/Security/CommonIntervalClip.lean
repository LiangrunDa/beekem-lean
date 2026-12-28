module

public import Proofs.BeeKEM.Security.CommonIntervalGroupTable
public import Proofs.BeeKEM.Security.CommonPrefixClip

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open Neighborhood (value)
open CoveringArray (Agrees)

variable {m q k d L w a : Nat} {t : Transcript (User m)} {use : Access m}
    {F : Template m q L w} {mark : User m → Bool} {cut : Nat}

def clipped (mark : User m → Bool) (cut : Nat) (C : Menu m q w) : Menu m q w :=
  ⟨restrict mark cut ∘ C.mask, C.fallback⟩

def adjustedTemplate (mark : User m → Bool) (cut : Nat) (F : Template m q L w) :
    Template m q L w :=
  ⟨fun j ↦ restrict mark cut ∘ F.build j, F.fallback⟩

theorem clipped_template (mark : User m → Bool) (cut : Nat) (F : Template m q L w) :
    clipped mark cut F.menu = (adjustedTemplate mark cut F).menu := rfl

theorem clipped_wired (mark : User m → Bool) (cut : Nat) (ok : F.Wired) :
    (adjustedTemplate mark cut F).Wired := by
  intro j b
  obtain ⟨i, eq⟩ := ok j b
  refine ⟨i, fun x y same ↦ ?_⟩
  rcases b with u | z
  · rfl
  change (if z.val < cut then false else (F.build j x).row z) =
    (if z.val < cut then false else (F.build j y).row z)
  exact by split <;> first | rfl | exact eq _ _ same

theorem clipped_blank :
    ValidMask use k t (restrict mark cut (Interval.blank m q)) ↔
      (¬ ∃ i : Slot q, Targets use t.log i) ∧
      ∀ b, mark b = true → (greatest q k t).initial b = true := by
  have off (i : Slot q) : (restrict mark cut (Interval.blank m q)).row i = false := by
    simp [restrict, Interval.blank]
  constructor
  · intro ok
    exact ⟨fun ⟨i, hit⟩ ↦ Bool.false_ne_true ((off i).symm.trans (ok.1 i hit)),
      (valid_iff_range.mp ok).2.2.1⟩
  · rintro ⟨none, first⟩
    have impossible (i) (h : (restrict mark cut (Interval.blank m q)).row i = true) :
        False := Bool.false_ne_true ((off i).symm.trans h)
    exact ⟨fun i hit ↦ (none ⟨i, hit⟩).elim, fun i h ↦ (impossible i h).elim,
      (greatest_wallet q k t).down first fun i h ↦ (impossible i h).elim⟩

def Hit (C : Menu m q w) (mark : User m → Bool) (cut : Nat) (k : Nat)
    (use : Access m) (t : Transcript (User m)) : Prop :=
  ∃ r, ValidMask use k t (restrict mark cut (C.mask r))

theorem hit_iff {C : Menu m q w} :
    Hit C mark cut k use t ↔ (clipped mark cut C).chosen k use t = true :=
  (Menu.chosen_iff (clipped mark cut C) k use t).symm

def Supports (F : Template m q L w) (mark : User m → Bool) (cut d k : Nat)
    (use : Access m) (t : Transcript (User m)) : Prop :=
  ValidMask use k t (restrict mark cut (Interval.blank m q)) ∨
    (adjustedTemplate mark cut F).Supports k use t d

theorem Supports.hit (ok : Supports F mark cut d k use t) (T : Grid.Table w d) :
    Hit (Grid.menu F T) mark cut k use t := by
  rcases ok with empty | ⟨j, s, v, few, valid⟩
  · exact ⟨0, empty⟩
  obtain ⟨r, agree⟩ := T.full s few v
  refine ⟨(finProdFinEquiv (j, r)).succ, ?_⟩
  rw [Grid.entry]
  exact valid _ agree

theorem Supports.of_dense (ok : F.Wired)
    (dense : ¬ Sample.scarce (clipped mark cut F.menu) k use t a) :
    Supports F mark cut (Pins.pinBudget a) k use t :=
  .inr ((clipped_wired mark cut ok).supports dense)

theorem simultaneous (w d : Nat) :
    ∃ T : Grid.Table w d, ∀ {m q L} (F : Template m q L w) mark cut k use t,
      Supports F mark cut d k use t → Hit (Grid.menu F T) mark cut k use t := by
  obtain ⟨T⟩ := Grid.exists_table w d
  exact ⟨T, fun _ _ _ _ _ _ ok ↦ ok.hit T⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
