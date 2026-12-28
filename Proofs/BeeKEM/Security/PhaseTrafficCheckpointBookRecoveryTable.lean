module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecovery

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

namespace Recovery

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

variable {lo : Wide.Slot q}

def rows (lo : Wide.Slot q) (early : User m → Bool) : Online m q (q+2) where
  initial := (table q early).initial
  read b j _ := decide (j.val+1 = b.val ∨ j.val+1 < b.val ∧ lo ≤ j)

theorem selected (b : Fin (q+2)) :
    ((rows lo early).planWith F.cut).selected b t =
      ((table q early).planWith (gate m lo).cut).selected b t := by
  change Mask.mk _ (fun j ↦ _) = Mask.mk _ (fun j ↦ _)
  apply congrArg
  funext j
  simp [Pack.Online.planWith,rows,table,Feature.cut,Feature.unpack_key,gate]

theorem convert {b : Fin (q+2)}
    (ok : Between (gate m lo) k (table q early) b t) : Between F k (rows lo early) b t := by
  constructor <;> rw [selected]
  · exact ok.initial
  · exact ok.row
  exact ok.wallet

def code (lo : Wide.Slot q) (early : User m → Bool) : Routine (rows lo early) where
  initial := (routine q early).initial
  read b j _ := ⟨decide (j.val+1 = b.val ∨ j.val+1 < b.val ∧ lo ≤ j),7⟩
  initial_value := (routine q early).initial_value
  read_value _ _ _ := rfl

theorem code_within (lo : Wide.Slot q) (early : User m → Bool) :
    (code lo early).Within (m+12) :=
  ⟨(within q early).initial,fun _ _ _ _ _ ↦ show 7 ≤ m+12 by omega⟩

open Private.Window

variable {P : Suite} {Ω : Type} {n : Nat}
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n m) (a : Nat)

theorem last_of_schedule
    (ok : Schedule (gate m lo) early (Public.visible ((D.derived f).game.run A k w ω))) :
    ∃ b, Between F a (rows lo early) b
      (Last.front a (Public.visible ((D.derived f).game.run A k w ω))) :=
  (Schedule.last D f k ω w A a ok).imp fun _ h ↦ convert h

theorem AtCut.last
    (ok : AtCut lo early (Public.visible ((D.derived f).game.run A k w ω))) :
    ∃ b, Between F a (rows lo early) b
      (Last.front a (Public.visible ((D.derived f).game.run A k w ω))) :=
  last_of_schedule D f k ω w A a (ok.schedule
    (Learning.Replayed.derived D f A k w ω.1 ω.2) (Truth.derived D f A k w ω))

end Recovery

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
