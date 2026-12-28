module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsCollect

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

open Instant
variable [DecidableEq U]
variable (fill : P.SK) (D : Data U Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n))
    (w : Nat → Bool) {p : Instant.Rule U} {a : Option U}

theorem masked (j : Nat) (st : Backend U Ω P) {s : Strategy U (Response U P n)}
    (ok : Instant.Ready p a s) (src : D.Sourced st.1.1) :
    let G := (D.derived f).game
    let hello : Response U P n := .inl (.ready (D.initial st.1.1.seed))
    let c := st.1.1.project
    let t := Instant.route p a c (Redact.extend fill 1 hello c s)
    Same (G.execute 1 ω w j st t) (G.execute 1 ω w j st s) := by
  induction s generalizing a j st with
  | stop => exact .refl _
  | ask r next ih =>
    let ans := (D.derived f).game.call 1 ω st r (resulting r (w j))
    let real := Instant.send a r
    let alt := (D.derived f).game.call 1 ω st real (resulting real (w j))
    have move : D.Progress st.1.1 ans.state.1.1 := by
      dsimp only [ans,resulting]
      rw [(D.derived_step f 1 ω st r (w j)).1]
      exact D.call_progress 1 ω st r _
    have probes : Instant.pending p r alt.reply = Instant.pending p r ans.reply := by
      cases r <;> rfl
    have deliver := Instant.kept fill D f ω ok st (w j)
    rw [Instant.Ready] at ok
    obtain ⟨state,_,eq,sub⟩ := Veil.same D f 1 ω st r (w j) (Instant.plan a) 0
    have h := Veil.keep D f 1 ω st r (w j) (Instant.plan a) 0 src
    have read := Redact.one fill 1 (Instant.plan a) 0 D f ω st r (w j) src
    have log := Veil.call D f 1 ω st r (w j) src
    have tail := ih ans.reply (a := Instant.pending p r ans.reply) (j+r.cost) ans.state
      (ok.2.2 _) (move.sourced src)
    dsimp only at tail
    rw [move.seed] at tail
    dsimp only [ans,alt,real,Instant.send,resulting] at tail probes deliver state eq h read log
    dsimp only [Redact.extend,Instant.route,Game.execute,Instant.send,Instant.answer,resulting]
    refine Same.record ?_ ?_
    case refine_2 =>
      dsimp only [Instant.send,resulting] at sub
      rcases sub with eq|⟨x,s,first,second⟩
      · exact congrArg Roster.item eq
      rw [first,second]
      rfl
    rw [probes,state,eq,h,Veil.cost,Redact.record_trim,log,read,deliver]
    exact tail

theorem wrapped {A : Veil.Player U P n} (ok : Available p A) :
    let G := (D.derived f).game
    Same (G.run (Instant.wrap fill p A) 1 w ω) (G.run A 1 w ω) := by
  intro G
  have rel : Same (G.run (Instant.wrap fill p A) 1 w ω)
      (G.run (EndFilter.wrap (Veil.test 1) A) 1 w ω) :=
    masked fill D f ω w 0 (G.init 1 ω).1
      ((ok (G.init 1 ω).2).gate (Veil.test 1) Observe.start) (D.empty_sourced _)
  rw [EndFilter.actual] at rel
  exact ⟨rel.dag,rel.log⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
