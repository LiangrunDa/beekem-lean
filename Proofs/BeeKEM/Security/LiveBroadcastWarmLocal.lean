module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmReports

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n q h d : Nat} {a : User m}
open Common.Route.Adaptive (Inputs Agree Field Epoch Local)

theorem earlier (z : Outcome a) (fits : z.stage.budget ≤ q) {i : Nat}
    (le : i ≤ z.early+1) :
    (z.window.mask q).row (Repeated.slot q i) = false := by
  let p := z.early
  let b := z.last.others.length
  have room : edge p b ≤ q+1 := z.stage.room fits
  have left := low_val room
  have right := high_val room
  have positive : p+3 ≤ edge p b := by unfold edge target; omega
  have start : low q p ≤ high q p b := Fin.le_iff_val_le_val.mpr (by omega)
  have address := Repeated.slot_val (m := i) (q := q) (by unfold p at *; omega)
  have before : ¬ low q p ≤ Repeated.slot q i := by
    intro h
    have idx := Fin.le_iff_val_le_val.mp h
    unfold p at *
    omega
  apply Bool.eq_false_iff.mpr
  intro mark
  exact before ((Interval.row_iff (omitUser := some a) start).mp mark).1

variable (hh : 0 < h) (k : Nat) {w y : Inputs P m q h}

theorem same_reports (z : Outcome a) (fits : z.stage.budget ≤ q)
    (same : Agree (z.window.mask q) w y) {j : Nat} (le : j ≤ z.early+1) :
    reports hh k a w j = reports hh k a y j := by
  have base : w (.localKey a) = y (.localKey a) :=
    same _ (by simp only [Field.allowed, Window.initial, mark, Outcome.window, Outcome.stage,
      End.stage, Stage.window, ne_eq, not_true_eq_false, decide_false, Bool.not_false])
  rw [reports, reports, Common.Route.Adaptive.Meter.Past.pairs, Common.Route.Adaptive.Meter.Past.pairs, base]
  apply congrArg (List.take k)
  apply congrArg (· ++ _)
  apply congrArg List.ofFn
  funext i
  have eq := same (.epoch (Repeated.slot q (j+1-(i.val+1))))
    (by rw [Field.allowed, earlier z fits (by omega)]; rfl)
  exact congrArg (fun t : Epoch P m q h ↦ t.1 ⟨0,hh⟩) eq

theorem same_pick (plan : Policy P a) (fits : Fits q plan)
    (agree : Agree ((picked hh k plan w).window.mask q) w y) :
    picked hh k plan w = picked hh k plan y := by
  let z := picked hh k plan w
  have keys := Common.Route.Adaptive.Meter.Past.initial_agree a agree
    (by change decide (some a ≠ some a) = false; simp)
    (fun u ne ↦ by change decide (some u ≠ some a) = true; simp [ne])
  rw [picked, picked, ← keys]
  exact replay _ _ _ _ (fun _ _ le ↦ same_reports hh k z (picked_budget _ _ _ fits w) agree le)

theorem local_choice (plan : Policy P a) (fits : Fits q plan) (s : Fin 1) :
    Local (Common.Route.branch (Window.design q k) s) (choose hh k plan) := by
  rintro _ _ _ x y agree rfl
  exact congrArg Outcome.window (same_pick hh k plan fits (w := x) (y := y) agree).symm

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm
