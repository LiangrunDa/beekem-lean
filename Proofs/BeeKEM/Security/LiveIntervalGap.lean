module

public import Proofs.BeeKEM.Security.LiveIntervalOffsets

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Interval

variable {m q L k : Nat} {g : DAG} {qs : List (Query (User m))}
    {s lo i : Slot q} {x : User m} {t : Transcript (User m)}

structure Gap (qs : List (Query (User m))) (s lo : Slot q) : Prop where
  le : s ≤ lo
  silent : ∀ j : Slot q, s ≤ j → j < lo → ∀ u, Query.update u (j.val+1) ∉ qs

theorem Gap.after (gap : Gap qs s lo) {j : Slot q} (left : s ≤ j) {u : User m}
    (up : Query.update u (j.val+1) ∈ qs) : lo ≤ j :=
  le_of_not_gt fun lt ↦ gap.silent j left lt u up

namespace Recovery

variable (r : Recovery g qs lo i x) (gap : Gap qs s lo)

include r gap

theorem padded_required : (mask (some x) s i).Required g qs := by
  apply required (gap.le.trans r.ordered)
  · intro j left right a rot b ne u before sensed prior
    obtain ⟨e, seen, late, fresh⟩ :=
      r.rows j (gap.after left rot) right a rot b ne u (before.trans_le gap.le) sensed prior
    exact ⟨e, seen, (Nat.succ_le_succ (show s.val ≤ lo.val from gap.le)).trans late, fresh⟩
  · rintro b eq j left right a rot
    obtain rfl := Option.some.inj eq
    exact r.leaf j (gap.after left rot) right a rot

theorem padded_timed : (mask (some x) s i).Timed g qs k (i.val+1) := by
  apply timed (gap.le.trans r.ordered)
  · exact fun b ne ↦ r.initial b (fun eq ↦ ne (congrArg some eq))
  · intro b v leak miss e seen up late early
    have pos : 0 < e := by omega
    let j : Slot q := ⟨e-1, by omega⟩
    have eq : j.val+1 = e := Nat.sub_add_cancel pos
    have left : s ≤ j := by change s.val ≤ j.val; omega
    have after : lo.val ≤ j.val := gap.after left (eq.symm ▸ up)
    exact r.later b v leak miss e seen up (by omega) early

end Recovery

namespace Offsets

variable {T : Offsets m L}

def AllowsGap (T : Offsets m L) (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∃ (j : Fin L) (lo : Slot q), Recovery t.dag t.log lo i (T.person j) ∧ Gap t.log (T.start i j) lo

theorem Allows.gap (ok : T.Allows i t) : T.AllowsGap i t := by
  obtain ⟨j, _, recov⟩ := (allows_iff _ _ _).mp ok
  exact ⟨j, _, recov, le_rfl, fun _ le lt ↦ (lt.not_ge le).elim⟩

theorem AllowsGap.cover (ok : T.AllowsGap i t) (k : Nat) : (T.menu q).CoversRequired k i t := by
  obtain ⟨j, _, recov, gap⟩ := ok
  exact ⟨j, recov.padded_required gap, recov.padded_timed gap⟩

theorem AllowsGap.good (ok : T.AllowsGap i t) : Good i t := by
  obtain ⟨j, lo, recov, _⟩ := ok
  exact .inr ⟨lo, _, recov⟩

def either (a b : User m) (d : Nat) : Offsets m 2 where
  person j := if j = 0 then a else b
  gap _ := d+1
  fallback := 0

theorem either_allows {a b x : User m} {d : Nat}
    (recov : Recovery t.dag t.log lo i x) (role : x = a ∨ x = b)
    (delta : lo.val+d = i.val ∨ lo.val+(d+1) = i.val)
    (prior : ∀ y, Query.update y lo.val ∉ t.log) : (either a b d).AllowsGap i t := by
  have padded (z : Fin 2) : Gap t.log ((either a b d).start i z) lo := by
    constructor
    · change i.val - (d+1) ≤ lo.val
      omega
    · intro j le lt y sent
      change i.val - (d+1) ≤ j.val at le
      change j.val < lo.val at lt
      rw [show j.val+1 = lo.val by omega] at sent
      exact prior y sent
  rcases role with rfl | rfl
  · exact ⟨0, lo, recov, padded 0⟩
  · exact ⟨1, lo, recov, padded 1⟩

end Offsets

end Proofs.BeeKEM.Security.Live.Wide.Select.Interval
