module

public import Proofs.BeeKEM.Security.PhaseOpeningRestored

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Opening

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

open IdealSecret SingleChallenge Common.Pack

variable {P : Suite} {Ω : Type} {n h : Nat} {A : Wide.Player P n m}

def Grammar (A : Wide.Player P n m) : Prop :=
  ∀ initial, let a := A (.inl (.ready initial))
    Follows [] a ∨ (∃ x, Resumes x .start a) ∨ Archive.Follows .start a

theorem Allowed.grammar (ok : Allowed A) : Grammar A :=
  fun initial ↦ .inl (ok initial)

theorem Grammar.scheduled (ok : Archive.Scheduled A) : Grammar A :=
  fun initial ↦ .inr (.inr (ok initial))

theorem Grammar.resumes (x : User m)
    (ok : ∀ initial, Resumes x .start (A (.inl (.ready initial)))) : Grammar A :=
  fun initial ↦ .inr (.inl ⟨x,ok initial⟩)

variable (D : Data (User m) Ω P n) (f : Transform Ω n)
  (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n))

theorem Grammar.good (ok : Grammar A) (i : Wide.Slot q) :
    let t := (D.derived f).game.run A k w ω
    t.guess = true → Screen.Marked i.val t → Interval.Good i t := by
  intro t yes mark
  obtain ⟨⟨a,ctr,challenge⟩,target⟩ := mark
  have order := serial_derived D f A k w ω
  have early := chronology D f A k w ω
  have align := Roster.aligned_derived D k ω w A f
  have own : Ordered (D.derivedFinal f A k w ω) := state_ordered D _
  have entries := Timing.entries_derived D k ω w A f
  let I := D.publicInputs ω.1
  let st := (D.controller.source.game.init k ω).1
  have orig : t = D.controller.source.game.run (D.adapt f k ω.1 w A) k w ω :=
    D.adapt_run ..
  rcases ok (D.initial ω.1) with clean | ⟨x,restart⟩ | policy
  · have path : Legal (t.log.map note) :=
      Follows.trace D f k w ω clean 0 ((D.derived f).game.init k ω).1 yes
    exact path.good order early align own entries target
  · have restored : Restored x .start st.1.1 t.log := by
      rw [orig] at yes ⊢
      exact Resumes.log D k ω w 0 st (restart.redirect I (f ω.1) k w (none,∅) 0)
        (fun _ _ _ p ↦ by contradiction) yes
    obtain ⟨e,cut⟩ := restored.boundary order early challenge (Nat.succ_pos _)
    exact cut.good align own entries target
  · left
    have timed := policy.redirect I (f ω.1) k w (none,∅) 0
    rw [orig] at challenge ⊢
    exact Archive.CutLog.of_order
      (Archive.covers_from D k ω w 0 st timed (fun _ _ _ p ↦ by contradiction)).2.2
      (Archive.enroll_from D k ω w 0 st timed).2.2 challenge (Nat.succ_pos _)

theorem Grammar.cover (ok : Grammar A) (i : Wide.Slot q) :
    let t := (D.derived f).game.run A k w ω
    Screen.Accept k i.val (Public.visible t) → (Interval.menu m q).CoversRequired k i t :=
  fun score ↦ (ok.good D f k w ω i score.1.2 score.2).covers k

def plan (m q k : Nat) := (Interval.menu m q).byRequired k

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat)

theorem ready (limit : Game.QueryBound A (q+1)) (room : Nat.clog 2 (q+2) < h)
    (ok : Grammar A) (x : Draw P m q h) :
    Ready (plan m q k) hh K e f A k x := by
  apply Select.Menu.ready_of_required _ _ _ _ _ _ _ _ limit room
  exact fun i _ ↦ ok.cover _ _ _ _ _ i

open MeasureTheory Batch.Path

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P Unit)

theorem original (limit : Game.QueryBound A (q+1)) (room : Nat.clog 2 (q+2) < h)
    (ok : Grammar A) : Original (plan m q k) hh K e S A k :=
  ae_of_all _ fun x ↦ ready hh K e _ k limit room ok x

theorem scope {B : Derived.Tagged P n m q} (limit : ∀ t, Game.QueryBound (B t) (q+1))
    (room : Nat.clog 2 (q+2) < h) (ok : ∀ t, Grammar (B t)) :
    Scope (plan m q k) hh K e f S B k :=
  ae_of_all _ fun x ↦ ready hh K e f k (limit _) room (ok _) x

end Opening
end Proofs.BeeKEM.Security.Live.Phase
