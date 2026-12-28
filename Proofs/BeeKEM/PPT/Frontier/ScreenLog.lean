module

public import Proofs.BeeKEM.PPT.Frontier.ScreenLogBase
import Proofs.BeeKEM.Security.VisibleRouteProjected

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.ScreenLog

open IdealSecret SingleChallenge
open Live Live.Wide.Select.Levels

variable {U Ω : Type} {P : Suite} {n : Nat} (p : Veil.Plan U)

private theorem project_eq (d : Nat) (qs : List (Query U)) :
    project p d qs = VisibleRoute.Narrow.maskLog p d qs := by
  induction qs generalizing d with
  | nil => rfl
  | cons r rs ih =>
    rw [project, ih]
    cases r <;> rfl

private theorem assemble {s t : Transcript U} (rel : Veil.Aligned s t)
    (log : s.log = project p 0 t.log) : s = masked p t := by
  change Transcript.mk s.dag s.log s.guess s.autoWin = _
  rw [rel.dag, log, rel.guess, rel.auto]
  rfl

variable [DecidableEq U] (fill : P.SK) (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Veil.Player U P n)

local notation "outer" =>
  Game.run (Source.game (Data.derived D f)) (Veil.guard p k (Redact.overlay fill k A)) k w ω
local notation "inner" =>
  Game.run (Source.game (Data.derived D f)) (Redact.player fill p A) k w ω

theorem projected_run : outer = masked p (EndFilter.accept (Veil.test k) inner) := by
  have rel := Veil.actual p D f k ω w (EndFilter.wrap (Veil.test k) (Redact.overlay fill k A))
  have log := VisibleRoute.Narrow.mask_log (v := k) D f ω w p
    (EndFilter.wrap (Veil.test k) (Redact.overlay fill k A))
  rw [Veil.commute, EndFilter.actual, (Redact.actual fill k p D f ω w A).1] at rel log
  exact assemble p rel (log.trans (project_eq p 0 _).symm)

theorem projected : (outer).log = project p 0 (inner).log :=
  congrArg Transcript.log (projected_run p fill D f k ω w A)

theorem projected_dag : (outer).dag = (inner).dag := by
  rw [projected_run p fill D f k ω w A]
  rfl

theorem projected_accept : Game.Accept k true outer ↔ Game.Accept k true inner := by
  rw [Veil.score, (Redact.actual fill k p D f ω w A).1]

theorem projected_of_accept (yes : Game.Accept k true outer) : outer = masked p inner := by
  rw [projected_run p fill D f k ω w A] at yes ⊢
  rw [(EndFilter.kept (Veil.test k) inner yes.2).1]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.ScreenLog
