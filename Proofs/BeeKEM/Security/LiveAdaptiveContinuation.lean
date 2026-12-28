module

public import Proofs.BeeKEM.Security.LiveAdaptiveObserver

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n : Nat} {T : Type} [DecidableEq U] (I : Public.Inputs U P) (k : Nat)
    (out : Public.Root U P → Bits n) (t : Nat → Bits n) (w : Nat → Bool)
    (save : Transcript U → T)

def prepend (qs : List (Query U)) (tr : Transcript U) : Transcript U :=
  {tr with log := qs ++ tr.log}

theorem serial (read : Choice U P n) (tail : Wave.Tail U P n) (st : Public.State U P)
    (j : Nat) (hs : List (Response U P n)) (rs : List (Request U)) :
    let z := online I k out t w (fun _ ↦ false) read st j hs rs
    let qs := record I k st z.1
    let start := feed I k st z.1
    ((I.script k st j save (execute (fun _ ↦ false) read tail rs hs)).fill out).eval
      (Controller.schedule w t) =
    ((I.script k start (j + challengeCount qs) (fun tr ↦ save (prepend qs tr)) (tail z.2)).fill out).eval
      (Controller.schedule w t) := by
  induction rs generalizing save st j hs with
  | nil => rfl
  | cons r rs ih =>
    let req := choose (fun _ ↦ false) read hs r
    let a := I.plain k st req
    let ys := hs ++ [Public.responseAt out t w j req a]
    let z := online I k out t w (fun _ ↦ false) read a.state (j+req.cost) ys rs
    let tr : Transcript U := ⟨Public.graph st, record I k a.state z.1, false, false⟩
    have cost : challengeCount (record I k st (req :: z.1)) =
        req.cost + challengeCount (record I k a.state z.1) := tr.count req a
    have auto (u : Request U) : (I.plain k st u).autoWin = false := by
      cases u <;> rfl
    dsimp only [execute, online]
    rw [Public.Inputs.script, Public.reading_eval, ih, cost, ← Nat.add_assoc]
    simp only [Transcript.record, auto, Bool.false_or, prepend, record, List.cons_append]
    rfl

theorem suffix (g : Public.Group U P) (used : Finset (U × Nat)) (j : Nat)
    {v : Status U} {A : Strategy U (Response U P n)} (ok : Follows v A) :
    ∃ z qs b, Chain v g qs z ∧
      ((I.script k (some g, used) j save A).fill out).eval (Controller.schedule w t) =
        save ⟨z.net.dag, qs, b, false⟩ := by
  induction A generalizing v g used j save with
  | stop b => exact ⟨g, [], b, .nil _ _, rfl⟩
  | ask r go ih =>
    let a := I.plain k (some g, used) r
    let y := Public.responseAt out t w j r a
    let q := r.record a
    obtain ⟨d, state, next, valid, obs⟩ := step I k out t w j v g used ok.1
    have allowed : Follows (v.record q) (go y) := by
      rw [show v.record q = v.observe r y from obs.symm]
      exact ok.2 y
    obtain ⟨z, qs, b, chain, eq⟩ := ih y (fun tr ↦ save (tr.record r a)) d a.state.2 (j+r.cost) allowed
    refine ⟨z, q :: qs, b, .cons next valid chain, ?_⟩
    have after : a.state = (some d, a.state.2) := Prod.ext state rfl
    have auto : a.autoWin = false := by cases r <;> rfl
    rw [Public.Inputs.script, Public.reading_eval, show (I.plain k (some g, used) r).state = _ from after]
    refine eq.trans ?_
    simp only [Transcript.record, auto, Bool.false_or]
    rfl

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation
