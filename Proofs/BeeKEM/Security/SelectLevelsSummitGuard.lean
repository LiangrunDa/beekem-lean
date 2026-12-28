module

public import Proofs.BeeKEM.Security.SelectLevelsSummitBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω Y : Type} [DecidableEq U] {d j k u v : Nat}

open Wide.Select.Common.Pack
variable {c : Nat}

def guard (c : Nat) : Live.Monitor.Policy U Y (Syntax.State U) where
  boot _ := ⟨none,2⟩
  allow s r := ⟨decide (item (r.record (Syntax.step s r)) ≤ c),21⟩
  step s r _ := ⟨(Syntax.step s r).state,15⟩

theorem cheap (c q : Nat) : (guard (U := U) (Y := Y) c).Within q 21 :=
  ⟨fun _ ↦ (by decide : 2 ≤ 21),fun _ _ _ _ _ ↦ le_rfl,fun _ _ _ _ _ _ _ ↦ (by decide : 15 ≤ 21)⟩

theorem guarded (c : Nat) (s : Syntax.State U) (a : Strategy U Y) :
    LateKeys.Bound c s ((guard c).guard false s a) := by
  induction a generalizing s with
  | stop => trivial
  | ask r next ih =>
    rw [Live.Monitor.Policy.guard]
    split
    next ok =>
      rw [LateKeys.Bound]
      refine ⟨?_,fun y ↦ ih y _⟩
      rintro x j rfl
      exact of_decide_eq_true ok
    trivial

theorem capped (c : Nat) (A : Game.Player U Y) :
    LateKeys.Ceiling c ((guard c).apply false A) :=
  fun y ↦ guarded c none (A y)

variable (D : Data U Ω P n) (f : Transform Ω n)
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem kept (j : Nat) (st : Backend U Ω P) (v : Observe.State U)
    (a : Strategy U (Response U P n)) (fit : Observe.Fits D ω.1 st.1.1 v v.log)
    (ok : top ((D.derived f).game.execute k ω w j st a).log ≤ c) :
    (D.derived f).game.execute k ω w j st ((guard c).guard false v.s a) =
      (D.derived f).game.execute k ω w j st a := by
  induction a generalizing j st v with
  | stop => rfl
  | ask r next ih =>
    let y := (D.derived f).game.call k ω st r (resulting r (w j))
    have step := fit.step (st := st) f k r (w j)
    have sent : r.record (Syntax.step v.s r) = r.record y := by
      have he := step.log
      rw [Observe.step_log] at he
      exact List.singleton_inj.mp (List.append_cancel_left he)
    change top (r.record y :: ((D.derived f).game.execute k ω w (j+r.cost) y.state
      (next y.reply)).log) ≤ c at ok
    rw [top,max_le_iff,← sent] at ok
    have allow : ((guard (Y := Response U P n) c).allow v.s r).value = true :=
      decide_eq_true ok.1
    rw [Live.Monitor.Policy.guard,ite_eq_left allow]
    exact congrArg (fun t ↦ Transcript.record t r y) (ih y.reply (j+r.cost) y.state
      (Observe.step v r).value ⟨step.sourced,step.original,step.shadow,rfl⟩ ok.2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit
