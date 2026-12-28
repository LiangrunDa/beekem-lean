module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealObserve
public import Proofs.BeeKEM.Security.CommonAutoFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Warm (Outcome End)
open Common.Route.Adaptive.Prefix (actual required)
open Common.Route.Adaptive.Prefix.Auto (follow)

variable {m n q h k j d : Nat} {a : User m}

open Common.Route.Adaptive.Prefix
open Common.Route (Tags)
open MeasureTheory Proofs.BeeKEM.Security.Batch.Path

def catalogue (m n q : Nat) (z : Trace P n m) : Common.Menu m q 1 :=
  menu z.win.founder z.win.early z.win.more q

structure Design (P : Suite) (n m : Nat) where
  founder : User m
  plan : Plan P n founder

namespace Design

variable (C : Tags P q → Design P n m)

def play : Derived.Tagged P (n+1) m q := fun t ↦ (C t).plan.player

def start : Starts P m q := fun t ↦ Span.others (C t).founder

def observers : Auto.Observers P (n+1) m q (Trace P n m) := fun t ↦ (C t).plan.observe

def Fits := ∀ t, (C t).plan.Fits q

variable (D : Data (User m) (Draw P m q h) P (n+1)) (f : Transform (Draw P m q h) (n+1))
    (k : Nat) (ok : Fits C)

include ok

theorem queries (tag : Tags P q) : Game.QueryBound (play C tag) (q+1) :=
  (C tag).plan.limit_player (ok tag)

omit ok in
theorem aligned (a : User m) (z : Outcome a) (p : Trace P n m × Nat)
    (win : p.1.win = z.window) (age : p.2 = z.early+1)
    (room : edge z.early z.last.others.length ≤ q+1) :
    restrict (Span.others a) p.2 ((catalogue m n q p.1).mask 0) =
      (menu a z.early z.last.others.length q).mask 0 := by
  rw [catalogue,win,age]
  have h := (Span.alignment (a := a) room).1
  simp only [Span.single, Nat.add_sub_cancel] at h
  exact h

theorem usable (x : Draw P m q h) (t : Nat → Bits (n+1)) (w : Nat → Bool) :
    let tr := Public.visible ((D.derived f).game.run (play C (Derived.tags x)) k w (x,t))
    Game.Accept k true tr →
      Auto.offers (catalogue m n q) (Common.all m) k (start C) (observers C) D f (play C) x tr := by
  let tag := Derived.tags x
  let B := (C tag).plan
  let z := chosen D f x k B
  have span := range D f x t w k B (ok tag)
  have room := Roster.queried D f x t w k (queries C ok tag) span
  have eq := summary D f x k B (ok tag)
  intro tr score
  have in_view : Range (C tag).founder z.early z.last.others.length tr :=
    ⟨span.active,span.between,span.recover⟩
  have logged : Timing.Actual tr.dag tr.log := Timing.actual_derived D k (x,t) w B.player f
  have valid := in_view.valid room logged score.1
  let info := Auto.summary (Span.others (C tag).founder) B.observe D f x k B.player
  have compatible := aligned (C tag).founder z info eq.1 eq.2.2 room
  change ∃ r, Common.ValidMask (Common.all m) k tr
    (restrict (Span.others (C tag).founder) info.2 ((catalogue m n q info.1).mask r))
  refine ⟨0, ?_⟩
  exact Eq.mp (congrArg (Common.ValidMask (Common.all m) k tr) compatible.symm) valid

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P Unit)

theorem checked :
    Auto.Checked (catalogue m n q) (Common.all m) k (start C) (observers C) D f (play C) S :=
  ae_of_all _ fun x t ↦ usable C D f k ok x t (fun _ ↦ false)

theorem zero :
    Auto.error (catalogue m n q) k (start C) (observers C) D f (play C) S = 0 :=
  (Auto.error_zero _ _ _ _ _ _ _ _).mpr (checked C D f k ok S)

end Design

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
