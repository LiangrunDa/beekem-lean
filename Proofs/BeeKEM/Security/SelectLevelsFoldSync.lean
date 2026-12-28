module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLink

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Public (boundary)
open Cost.Exposed (AnswerTo)
open Driver Driver.Match

variable {D E : Driver P n m} {a b k cut : Nat} {bits : Nat → Bits n}
    {s : Public.State (User m) P} {req : Request (User m)}
    {qs : List (Query (User m))} {next : AnswerTo (User m) P n → Plan P n m}

def untilOp (a : Nat) : List (Query (User m)) → List (Query (User m))
  | [] => []
  | x :: xs => x :: (if (Roster.item x).map Prod.fst = some a then [] else untilOp a xs)

structure Joint (a : Nat) (t r : Transcript (User m)) : Prop where
  part : Segment a t r
  log : untilOp a t.log = untilOp a r.log

theorem Joint.record {t r : Transcript (User m)} {f : Public.Frame (User m) P}
    (eq : Joint a t r) (low : ∀ e, Roster.item (req.record f) = some e → e.1 ≤ a) :
    Joint a (t.record req f) (r.record req f) := by
  refine ⟨eq.part.record low,?_⟩
  simp only [Transcript.record,untilOp,eq.log]

theorem Joint.finish (k cut : Nat) (bits : Nat → Bits n)
    (pos : 0 < a) (reg : Regular s.1) (le : boundary s.1 ≤ a)
    (last : Last a req (D.input.plain k s req) (E.input.plain k s req))
    (next : AnswerTo (User m) P n → Plan P n m) :
    Joint a (D.run k cut bits s (.ask req next)) (E.run k cut bits s (.ask req next)) := by
  refine ⟨Driver.Match.finish k cut bits pos reg le last next,?_⟩
  obtain ⟨z,hz⟩ := (Move.plain D.input k s reg req).hit le last.1
  rw [D.ask,E.ask]
  simp only [Transcript.record,untilOp,← last.2.2.2,hz,Option.map_some,↓reduceIte]

theorem Link.segment (eq : Link a k qs D E) (pos : 0 < a)
    (le : boundary s.1 ≤ a) (A : Plan P n m)
    (cur : Pending qs D s (D.run k cut bits s A)) :
    Joint a (D.run k cut bits s A) (E.run k cut bits s A) := by
  induction A generalizing s with
  | stop => exact ⟨⟨rfl,(fun _ h ↦ nomatch h),fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩,rfl⟩
  | ask req next ih =>
    rcases eq.once le cur with ⟨same,both⟩ | last
    · by_cases early : boundary (D.input.plain k s req).state.1 ≤ a
      · have mv := Move.plain D.input k s cur.reg req
        have after := cur.step
        rw [D.ask,E.ask,← same,← both]
        apply Joint.record _ (fun z hz ↦ (mv.upper _ hz).trans le)
        dsimp only at after
        unfold Driver.rest at after ⊢
        split
        · rename_i pass
          rw [ite_eq_left pass] at after
          exact ih _ early after
        exact ⟨⟨rfl,(fun _ h ↦ nomatch h),fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩,rfl⟩
      apply Joint.finish k cut bits pos cur.reg le _ next
      rw [← same]
      exact ⟨Nat.lt_of_not_ge early,Nat.lt_of_not_ge early,rfl,rfl⟩
    exact Joint.finish k cut bits pos cur.reg le last next

theorem Link.compare (pos : 0 < a) (A : Plan P n m)
    (eq : Link a k (D.run k cut bits (none,∅) A).log D E) :
    Joint a (D.run k cut bits (none,∅) A) (E.run k cut bits (none,∅) A) :=
  eq.segment (s := (none,∅)) pos pos A (Pending.start D _)

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
