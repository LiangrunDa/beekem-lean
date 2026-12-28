module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open SingleChallenge IdealSecret Live.Wave Live.Growing
open Live.Growing.RepeatedRecovery

variable {U Ω : Type} {P : Suite} {n m q k r : Nat} {a x : U} {xs : List U}
    {i j : Nat} {v : View} {g d : Public.Group U P}

open Wide
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Phase.Traffic.Checkpoints.Check.Paths (Path)

namespace Adaptive

variable {σ : Type} {a : User m} {xs : List (User m)} {d u : Nat}

variable (D : Decisions P n m σ)

def fold (s : σ) : List (Answer P n m) → σ
  | [] => s
  | y :: ys => fold (D.read s y).value ys

theorem fold_append (s : σ) (ys zs : List (Answer P n m)) :
    fold D s (ys ++ zs) = fold D (fold D s ys) zs := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih => exact ih _

section

variable {T : Type} (I : Public.Inputs (User m) P) (k : Nat)
    (out : Public.Root (User m) P → Bits n) (t : Nat → Bits n) (w : Nat → Bool)
    (st : Public.State (User m) P) (j : Nat) (save : Transcript (User m) → T)
    (s : σ) (rs : Queue m)

theorem splice (a : User m) (xs : List (User m)) (r : Nat) :
    let p := fold D s (responses I k out t w st j rs)
    let tail := finish a xs (rounds r (D.extend p).value)
    ((I.script k st j save (walk D (after D a xs r) s rs)).fill out).eval
        (Controller.schedule w t) =
    ((I.script k st j save (walk D (stop D) s (rs ++ tail))).fill out).eval
        (Controller.schedule w t) := by
  induction rs generalizing st j save s with
  | nil => rfl
  | cons y ys ih =>
    dsimp only [responses, fold, List.cons_append]
    rw [walk, Public.Inputs.script, Public.reading_eval, walk, Public.Inputs.script,
      Public.reading_eval]
    exact ih _ _ _ _

theorem stop_eval :
    ((I.script k st j save (walk D (stop D) s rs)).fill out).eval
        (Controller.schedule w t) =
    save ⟨Public.graph (feed I k st rs), Wave.record I k st rs,
      (D.guess (fold D s (responses I k out t w st j rs))).value, false⟩ := by
  induction rs generalizing st j save s with
  | nil => rfl
  | cons y ys ih =>
    rw [walk, Public.Inputs.script, Public.reading_eval, ih]
    have auto : (I.plain k st y).autoWin = false := by cases y <;> rfl
    simp only [Transcript.record, auto, Bool.false_or, Wave.record, responses, fold]
    rfl

end

variable (B : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (w : Nat → Bool) (ω : Coins Ω (Bits n))

def replies (rs : Queue m) :=
  responses (B.publicInputs ω.1) k (Growing.output B f ω.1) ω.2 w (none, ∅) 0 rs

def state (rs : Queue m) :=
  fold D (D.init (.inl (.ready (B.initial ω.1)))).value (replies B f k w ω rs)

variable (a : User m) (xs : List (User m)) (r : Nat)

def turns := rounds r (D.extend (state D B f k w ω (start a xs))).value

def vote := (D.guess (state D B f k w ω (requests a xs (turns D B f k w ω a xs r)))).value

theorem actual :
    Public.visible ((B.derived f).game.run (play D a xs r) k w ω) =
    Public.visible ((B.derived f).game.run (Growing.play
      (requests a xs (turns D B f k w ω a xs r))
      (fun _ ↦ vote D B f k w ω a xs r)) k w ω) := by
  rw [B.derived_tree, B.derived_tree, Public.Inputs.tree, Public.Inputs.tree,
    play, Growing.play, splice]
  rw [stop_eval, Growing.eval, vote, requests, List.append_assoc]
  rfl

theorem reached (good : (a :: xs).Nodup) :
    History a xs (turns D B f k w ω a xs r)
      (Public.visible ((B.derived f).game.run (play D a xs r) k w ω)) := by
  rw [actual]
  exact Gather.history B f k _ w ω _ good

theorem voted :
    ((B.derived f).game.run (play D a xs r) k w ω).guess = vote D B f k w ω a xs r := by
  change (Public.visible ((B.derived f).game.run (play D a xs r) k w ω)).guess = _
  rw [actual, B.derived_tree, Public.Inputs.tree, Growing.play, Growing.eval]
  rfl

theorem score (good : (a :: xs).Nodup) :
    Game.Accept k true ((B.derived f).game.run (play D a xs r) k w ω) ↔
      (0 < k ∧ k ≤ turns D B f k w ω a xs r) ∧ vote D B f k w ω a xs r = true := by
  rw [Game.Accept, voted]
  exact and_congr_left' ((reached D B f k w ω a xs r good).window k)

end Adaptive

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
