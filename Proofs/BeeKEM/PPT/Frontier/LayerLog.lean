module

public import Proofs.BeeKEM.PPT.Frontier.LayerService

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open IdealSecret (Bits)

namespace Layers

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

open Inspect
open Levels.Meter (input step_value)

section One
variable {D : Suite} {M Q h n d : Nat} {s : Public.State (User M) D}
    (R : Levels.Profile M Q) (hh : 0 < h) (fill : D.SK) (bk : Select.Book D)
    (x : Draw D M Q h) (C : Wide.Meter.Cache D M Q h) (limit : Nat) (u : Nat → Bits n)
    (value : Public.Root (User M) D → Bits n) (k : Nat) (req : Request (User M))

theorem no_win (s : Public.State (User M) D) :
    (hostCall (session R hh fill bk x C limit u value) k s req).autoWin = false := by
  simp only [hostCall, session, step_value R fill bk x C hh k limit u value]
  cases req <;> rfl

theorem within_step (ok : Within d s.1) :
    Within (d+1) (hostCall (session R hh fill bk x C limit u value) k s req).state.1 := by
  simp only [hostCall, session, step_value R fill bk x C hh k limit u value]
  exact ok.plain _ _ _

theorem within_entry (ok : Within d s.1) (le : d ≤ Q+1) :
    (queryCode (req.record (hostCall (session R hh fill bk x C limit u value)
      k s req))).length ≤ entryBudget M Q := by
  refine entryBudget_le req _ ?_ ?_
  · simp only [hostCall, session, step_value R fill bk x C hh k limit u value]
    exact ok.op le _ k req
  · rintro y rfl
    simp only [hostCall, session, step_value R fill bk x C hh k limit u value]
    exact ok.snap le _ k y

end One

variable {S : Setup P bits} {t : Seat m q r} {f : MapKey (P t.z) (bits t.z)}
    {v : t.Scene P bits} {R : Levels.Profile (m t.z) (q t.z)}
    {st : Public.State (User (m t.z)) (P t.z)} {i : Nat}
    {log : List (Query (User (m t.z)))} {win : Bool}

theorem reached_within (h : reached t S f v R st i log win) : Within log.length st.1 := by
  unfold reached at h
  induction h with
  | start => exact .empty
  | after _ req ih =>
    rw [List.length_append, List.length_singleton]
    unfold trialGame game
    exact within_step _ _ _ _ _ _ _ _ _ _ req ih

theorem reached_boundary (h : reached t S f v R st i log win) :
    Public.boundary st.1 ≤ log.length + 1 := by
  cases eq : st.1 with
  | none => exact Nat.succ_le_succ (Nat.zero_le _)
  | some g => exact (reached_within h g eq).1

theorem reached_bound (h : reached t S f v R st i log win) (le : log.length ≤ q t.z + 1) :
    DagBound (q t.z) (Public.graph st) :=
  (reached_within h).bound le

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
