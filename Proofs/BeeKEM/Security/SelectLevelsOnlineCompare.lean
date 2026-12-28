module

public import Proofs.BeeKEM.Security.SelectLevelsOnlineMatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

open Public (boundary)
open Cost.Exposed (AnswerTo)
namespace Driver.Match

variable {D E : Driver P n m} {a : Nat}
    {s : Public.State (User m) P} {req : Request (User m)}

theorem finish (k cut : Nat) (bits : Nat → Bits n)
    (pos : 0 < a) (reg : Regular s.1) (le : boundary s.1 ≤ a)
    (last : Last a req (D.input.plain k s req) (E.input.plain k s req))
    (next : AnswerTo (User m) P n → Plan P n m) :
    Segment a (D.run k cut bits s (.ask req next)) (E.run k cut bits s (.ask req next)) := by
  have l := Move.plain D.input k s reg req
  have r := Move.plain E.input k s reg req
  let f := D.input.plain k s req
  let g := E.input.plain k s req
  have left := D.later k cut bits _ l.reg (D.rest cut bits f req next) last.1
  have right := E.later k cut bits _ r.reg (E.rest cut bits g req next) last.2.1
  rw [← last.2.2.1] at right
  rw [D.ask,E.ask]
  exact Segment.finish left right pos (l.hit le last.1) last.2.2.2

theorem segment (eq : Match a D E) (k cut : Nat) (bits : Nat → Bits n)
    (pos : 0 < a) (reg : Regular s.1) (le : boundary s.1 ≤ a) (A : Plan P n m) :
    Segment a (D.run k cut bits s A) (E.run k cut bits s A) := by
  induction A generalizing s with
  | stop =>
    exact ⟨rfl,(fun _ h ↦ nomatch h),fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
  | ask req next ih =>
    rcases eq.once k cut bits s le req with ⟨same,gate⟩ | last
    · by_cases early : boundary (D.input.plain k s req).state.1 ≤ a
      · have mv := Move.plain D.input k s reg req
        have y := eq.reply_eq k cut bits s le req
        have both : D.rest cut bits (D.input.plain k s req) req next =
            E.rest cut bits (D.input.plain k s req) req next := by
          have px : D.pass cut bits req (D.input.plain k s req) =
              E.pass cut bits req (D.input.plain k s req) := by
            simp only [pass]
            rw [← y,← eq.has,← gate]
          rw [rest,rest,px,y]
        rw [D.ask,E.ask,← same,← both]
        apply Segment.record _ (fun z hz ↦ (mv.upper _ hz).trans le)
        unfold rest
        split
        · exact ih _ mv.reg early
        exact ⟨rfl,(fun _ h ↦ nomatch h),fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
      apply finish k cut bits pos reg le _ next
      rw [← same]
      exact ⟨Nat.lt_of_not_ge early,Nat.lt_of_not_ge early,rfl,rfl⟩
    exact finish k cut bits pos reg le last next

theorem through (eq : Match a D E) (k cut : Nat) (bits : Nat → Bits n)
    (pos : 0 < a) (A : Plan P n m) :
    Through q h a (D.run k cut bits (none,∅) A) (E.run k cut bits (none,∅) A) :=
  (eq.segment k cut bits pos (s := (none,∅)) trivial pos A).through
    (D.clean k cut bits (none,∅) trivial A)

end Driver.Match

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
