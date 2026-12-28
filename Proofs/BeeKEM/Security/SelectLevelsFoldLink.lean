module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLocal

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

def bridge (D E : Driver P n m) : Driver P n m :=
  { E with input := { E.input with compromise := D.input.compromise }, has := D.has }

structure Link (a k : Nat) (qs : List (Query (User m))) (D E : Driver P n m) : Prop where
  common : Match a D (bridge D E)
  snapshots : ∀ s : GroupAt m P, boundary s ≤ a → Wave.Verified D.input s →
    Story qs s → ∀ u, Query.compromise u (view s u) ∈ qs →
      D.input.Needs E.input k s (.compromise u) ∧
      Screen.pass D.has (.compromise u) (.inl (.snapshot (D.input.snapshot s k u)) :
        AnswerTo (User m) P n) =
      Screen.pass E.has (.compromise u) (.inl (.snapshot (D.input.snapshot s k u)) :
        AnswerTo (User m) P n)

namespace Link

theorem at_ask (eq : Link a k qs D E) (le : boundary s.1 ≤ a)
    (cur : Pending qs D s (D.run k cut bits s (.ask req next))) :
    let f := D.input.plain k s req
    (bridge D E).input.plain k s req = E.input.plain k s req ∧
      Screen.pass D.has req (D.answer cut bits req f) =
        Screen.pass E.has req (D.answer cut bits req f) := by
  cases req with
  | compromise u =>
    have leak : Query.compromise u (view s.1 u) ∈ qs := by
      apply cur.sub
      rw [D.ask]
      exact List.mem_cons_self
    obtain ⟨need,screen⟩ := eq.snapshots s.1 le cur.authentic cur.story u leak
    refine ⟨Public.Inputs.plain_eq _ _ ?_,screen⟩
    have init : D.input.initial = E.input.initial := eq.common.initial
    change D.input.compromise u (E.input.retained s.1 k u) = _
    have same : E.input.retained s.1 k u = D.input.retained s.1 k u := by
      simp only [Public.Inputs.retained,init]
    nth_rw 1 [same]
    exact need
  | create u xs => rcases s with ⟨_ | g,used⟩ <;> cases xs <;> exact ⟨rfl,rfl⟩
  | _ => rcases s with ⟨_ | g,used⟩ <;> exact ⟨rfl,rfl⟩

theorem once (eq : Link a k qs D E) (le : boundary s.1 ≤ a)
    (cur : Pending qs D s (D.run k cut bits s (.ask req next))) :
    let f := D.input.plain k s req
    let g := E.input.plain k s req
    (f = g ∧ D.rest cut bits f req next = E.rest cut bits f req next) ∨ Last a req f g := by
  obtain ⟨frame,screen⟩ := eq.at_ask le cur
  have step := eq.common.once k cut bits s le req
  dsimp only at step
  rw [frame] at step
  rcases step with ⟨same,gate⟩ | last
  · left
    refine ⟨same,?_⟩
    let f := D.input.plain k s req
    have y : D.answer cut bits req f = E.answer cut bits req f :=
      eq.common.reply_eq k cut bits s le req
    have px : D.pass cut bits req f = E.pass cut bits req f := by
      simp only [Driver.pass]
      rw [← y,screen]
      exact congrArg (fun b ↦ b && Screen.pass E.has req (D.answer cut bits req f)) gate
    rw [Driver.rest,Driver.rest,px,y]
  exact Or.inr last

end Link

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
