module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBook
public import Proofs.BeeKEM.Security.PhasePrivateWindowBookRisk

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

open Private.Window
open Agreement.Observe.Windows (latest_pre)

variable {P : Suite} {Ω : Type} {n : Nat}
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n m)

theorem planned {a : Nat}
    (ok : Check.Steps F early [] (Public.visible ((D.derived f).game.run A k w ω)).log)
    (prev : Previous F (Public.visible ((D.derived f).game.run A k w ω)))
    (safe : BeePred ((D.derived f).game.run A k w ω).dag a
      ((D.derived f).game.run A k w ω).log) :
    ∃ b, Between F a (table q early) b (Public.visible ((D.derived f).game.run A k w ω)) := by
  have real := Learning.Replayed.derived D f A k w ω.1 ω.2
  have log := (Truth.derived D f A k w ω).log
  have full := ok.checked log.toActual real (Opening.chronology D f A k w ω)
    (Traffic.ordered D f A k w ω)
  exact exists_between (full.suitable log safe) (ok.direct real) prev

theorem last_run (a : Nat)
    (ok : Check.Steps F early [] (Public.visible ((D.derived f).game.run A k w ω)).log)
    (prev : Previous F (Public.visible ((D.derived f).game.run A k w ω))) :
    ∃ b, Between F a (table q early) b
      (Last.front a (Public.visible ((D.derived f).game.run A k w ω))) := by
  let t := Public.visible ((D.derived f).game.run A k w ω)
  let B := Agreement.Observe.Windows.Only.player a A
  let v := Public.visible ((D.derived f).game.run B k w ω)
  have eq : v = Last.front a t := Last.front_eq D f k ω w A a
  have sub : v.log <+: t.log := by rw [eq]; exact latest_pre a t.log
  have yes : BeePred v.dag a v.log := eq.symm ▸ Last.front_safe a t
  rw [← eq]
  exact planned D f k ω w B (earlier ok sub) (prev.shorten sub) yes

theorem last_plain (a q : Nat) (ok : Check.Allowed (every m q) early A) :
    ∃ b, Between (every m q) a (table q early) b
      (Last.front a (Public.visible ((D.derived f).game.run A k w ω))) :=
  last_run D f k ω w A a (ok.steps D f k w ω) (Previous.plain _)

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
