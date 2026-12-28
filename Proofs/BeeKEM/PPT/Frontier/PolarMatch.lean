module

public import Proofs.BeeKEM.PPT.Frontier.PolarClock
public import Proofs.BeeKEM.PPT.Frontier.PolarSchedule
public import Proofs.BeeKEM.PPT.Frontier.PolarCost

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Polar

variable {U Ω : Type} {P : Suite} {n M Q h : Nat}

open IdealSecret SingleChallenge
open Agreement

variable [DecidableEq U]

structure Aligns (p : Veil.Plan U) (k : Nat) (h u : Transcript U) : Prop where
  accept : Game.Accept k true h ↔ Game.Accept k true u
  exact_on : Game.Accept k true h → h = ScreenLog.masked p u

omit [DecidableEq U] in
theorem Aligns.screen {p : Veil.Plan U} {k : Nat} {h u : Transcript U}
    (ok : Aligns p k h u) (i : Nat) : Screen.Accept k i h ↔ Screen.Accept k i u := by
  unfold Screen.Accept
  by_cases yes : Game.Accept k true h
  · rw [ok.accept]
    exact and_congr_right fun _ ↦ by rw [ok.exact_on yes,marked]
  simp only [iff_false_intro yes,iff_false_intro (mt ok.accept.mpr yes), false_and]

theorem align (D : Data U Ω P n) (F : Transform Ω n) (k : Nat)
    (A : Veil.Player U P n) (fill : P.SK) (p : Veil.Plan U)
    (x : Ω) (c : Nat) (t : Nat → Bits n) :
    Aligns p k (Screen.view D F k (Veil.guard p k (Redact.overlay fill k A)) x (ReadTree.cut c t))
      (Screen.view D F k (Redact.player fill p A) x (ReadTree.cut c t)) := by
  let B := Redact.player fill p A
  let O := Veil.guard p k (Redact.overlay fill k A)
  let v := ReadTree.cut c t
  let l := (Screen.view D F k B x v).log
  let w := use l c
  let y := tape l t
  let u := Controller.schedule w y
  have inner : Screen.view D F k B x u = Screen.view D F k B x v :=
    view_eq D F k B x v u (along l c t)
  have eq : slots l = slots (Screen.view D F k O x u).log := by
    change slots (Screen.view D F k B x v).log = _
    rw [← inner]
    unfold u O B
    rw [sampled,sampled,ScreenLog.projected_run p fill D F k (x,y) w A]
    exact (slots_project p 0 _).symm
  have outer := view_eq D F k O x u v
    (fun a i mem r ↦ (along_same eq c t a i mem r).symm)
  change Aligns p k (Screen.view D F k O x v) (Screen.view D F k B x v)
  rw [outer,← inner]
  unfold u
  rw [sampled,sampled]
  exact ⟨ScreenLog.projected_accept p fill D F k (x,y) w A,
    fun yes ↦ congrArg Public.visible (ScreenLog.projected_of_accept p fill D F k (x,y) w A yes)⟩

end Polar

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
