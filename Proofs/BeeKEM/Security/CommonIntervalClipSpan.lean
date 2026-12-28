module

public import Proofs.BeeKEM.Security.CommonIntervalClipRun
public import Proofs.BeeKEM.Security.CommonIntervalFlexible

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span

variable {m q k cut start : Nat} {t : Transcript (User m)} {use : Access m}
    {mark : User m → Bool} {lo hi i j : Slot q}

def piece (mark : User m → Bool) (start : Nat) (hi : Slot q) : Mask m q :=
  ⟨mark, fun i ↦ decide (start ≤ i.val ∧ i ≤ hi)⟩

theorem row : (piece mark start hi).row i = true ↔ start ≤ i.val ∧ i ≤ hi :=
  decide_eq_true_iff

theorem clip (mark initial : User m → Bool) (cut start : Nat) (hi : Slot q) :
    restrict mark cut (piece initial start hi) = piece mark (max cut start) hi := by
  refine congrArg₂ Mask.mk rfl (funext fun i ↦ ?_)
  rw [Bool.eq_iff_iff]
  change (restrict mark cut (piece initial start hi)).row i = true ↔
    (piece mark (max cut start) hi).row i = true
  by_cases old : i.val < cut
  · simp [restrict, piece, old, old.not_ge, max_le_iff]
  simp [restrict, piece, old, Nat.le_of_not_gt old, max_le_iff]

theorem trim (ok : ValidMask use k t (piece mark start hi))
    (top : Interval.Latest use t.log i) : ValidMask use k t (piece mark start i) := by
  have le := (row.mp (ok.1 i top.hit)).2
  have incl (a) (yes : (piece mark start i).row a = true) :
      (piece mark start hi).row a = true :=
    row.mpr ((row.mp yes).imp_right fun lt ↦ lt.trans le)
  refine ⟨fun j hit ↦ row.mpr ⟨(row.mp (ok.1 j hit)).1, top.last j hit⟩,
    ?_, ok.2.2.down (fun _ h ↦ h) incl⟩
  intro j yes
  obtain ⟨init, more⟩ := ok.2.1 j (incl j yes)
  exact ⟨init, fun r dep ↦ row.mpr ⟨(row.mp (more r dep)).1,
    dep.lt.le.trans (row.mp yes).2⟩⟩

def ends (m q start : Nat) : Menu m q (q+2) where
  mask := Fin.cases (Interval.blank m q) (fun r ↦ piece (fun _ ↦ false) start r)
  fallback := 0

abbrev count (q : Nat) := (q+1)*(q+1)+1

def windows (m q : Nat) : Menu m q (count q) where
  mask := Fin.cases (Interval.blank m q) fun r ↦
    let p : Slot q × Slot q := finProdFinEquiv.symm r
    piece (fun _ ↦ false) p.1.val p.2
  fallback := 0

theorem count_poly {q : Nat → Nat} (pq : PolyBound q) :
    PolyBound (fun z ↦ count (q z)) :=
  let p := pq.add (PolyBound.const 1)
  (p.mul p).add (PolyBound.const 1)

theorem ends_at (mark : User m → Bool) (cut start : Nat) (hi : Slot q) :
    restrict mark cut ((ends m q start).mask hi.succ) = piece mark (max cut start) hi := by
  simp only [ends, Fin.cases_succ, clip]

theorem window_at (mark : User m → Bool) (cut : Nat) (lo hi : Slot q) :
    restrict mark cut ((windows m q).mask (finProdFinEquiv (lo,hi)).succ) =
      piece mark (max cut lo.val) hi := by
  simp only [windows, Fin.cases_succ, Equiv.symm_apply_apply, clip]

theorem no_targets {w : Nat} {C : Menu m q w} (hit : Hit C mark cut k use t)
    (none : ¬ ∃ i : Slot q, Targets use t.log i) :
    ValidMask use k t (restrict mark cut (Interval.blank m q)) := by
  obtain ⟨_, ok⟩ := hit
  exact clipped_blank.mpr ⟨none, (valid_iff_range.mp ok).2.2.1⟩

theorem ends_iff :
    Hit (ends m q start) mark cut k use t ↔
      ValidMask use k t (restrict mark cut (Interval.blank m q)) ∨
      ∃ hi : Slot q, Interval.Latest use t.log hi ∧ ValidMask use k t (piece mark (max cut start) hi) := by
  constructor
  · intro hit
    by_cases asked : ∃ i : Slot q, Targets use t.log i
    · obtain ⟨i, top⟩ := Interval.exists_latest asked
      obtain ⟨r, valid⟩ := hit
      cases r using Fin.cases with
      | zero => exact .inl valid
      | succ j =>
        rw [ends_at] at valid
        exact .inr ⟨i, top, trim valid top⟩
    exact .inl (no_targets hit asked)
  · rintro (empty | ⟨hi, _, ok⟩)
    · exact ⟨0, empty⟩
    exact ⟨hi.succ, (ends_at mark cut start hi).symm ▸ ok⟩

theorem windows_iff :
    Hit (windows m q) mark cut k use t ↔
      ValidMask use k t (restrict mark cut (Interval.blank m q)) ∨
      ∃ lo hi : Slot q, cut ≤ lo.val ∧ Interval.Latest use t.log hi ∧
        ValidMask use k t (piece mark lo.val hi) := by
  constructor
  · intro hit
    by_cases asked : ∃ i : Slot q, Targets use t.log i
    · obtain ⟨i, top⟩ := Interval.exists_latest asked
      obtain ⟨r, valid⟩ := hit
      cases r using Fin.cases with
      | zero => exact .inl valid
      | succ j =>
        obtain ⟨⟨l,h⟩, rfl⟩ := (finProdFinEquiv (m := q+1) (n := q+1)).surjective j
        rw [window_at] at valid
        have within := (row.mp (valid.1 i top.hit)).1.trans_lt i.isLt
        exact .inr ⟨⟨_, within⟩, i, le_max_left _ _, top, trim valid top⟩
    exact .inl (no_targets hit asked)
  · rintro (empty | ⟨l, h, later, _, ok⟩)
    · exact ⟨0, empty⟩
    refine ⟨(finProdFinEquiv (l,h)).succ, ?_⟩
    rwa [window_at, max_eq_right later]

theorem ends_subset (hit : Hit (ends m q start) mark cut k use t) :
    Hit (windows m q) mark cut k use t := by
  rw [windows_iff]
  rcases ends_iff.mp hit with empty | ⟨hi, top, ok⟩
  · exact .inl empty
  have within := (row.mp (ok.1 hi top.hit)).1.trans_lt hi.isLt
  exact .inr ⟨⟨_, within⟩, hi, le_max_left _ _, top, ok⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span
