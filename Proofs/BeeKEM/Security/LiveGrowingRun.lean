module

public import Proofs.BeeKEM.Security.LiveWaveRoundSafe
public import Proofs.BeeKEM.Security.LiveDerivedTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing

open IdealSecret Wave

variable {U T : Type} {P : Suite} {n k : Nat}

def play (rs : List (Request U)) (guess : Round.Judge U P n) : Game.Player U (Response U P n) :=
  fun y ↦ perform (fun h ↦ .stop (guess h)) rs [y]

theorem budget (rs : List (Request U)) (guess : Round.Judge U P n) :
    Game.QueryBound (play rs guess) rs.length := by
  intro y
  simpa only [play, Nat.zero_add] using
    perform_within (tail := fun h ↦ .stop (guess h)) (q := 0) (fun _ ↦ True.intro) rs [y]

variable [DecidableEq U] {I : Public.Inputs U P}

structure Run (I : Public.Inputs U P) (k : Nat) (s : Public.State U P)
    (rs : List (Request U)) (d : Public.State U P) (qs : List (Query U)) : Prop where
  state : feed I k s rs = d
  log : record I k s rs = qs

namespace Run

variable {s d b : Public.State U P} {rs rw : List (Request U)} {qs qw : List (Query U)}

theorem nil (I : Public.Inputs U P) (k : Nat) (s : Public.State U P) :
    Run I k s [] s [] := ⟨rfl, rfl⟩

theorem one {r : Request U} {q : Query U}
    (step : (I.plain k s r).state = d) (query : r.record (I.plain k s r) = q) :
    Run I k s [r] d [q] := ⟨step, congrArg (fun v ↦ [v]) query⟩

theorem cons {r : Request U} {q : Query U} (step : (I.plain k s r).state = b)
    (query : r.record (I.plain k s r) = q) (rest : Run I k b rs d qs) :
    Run I k s (r :: rs) d (q :: qs) := by
  subst b q
  exact ⟨rest.state, congrArg (List.cons _) rest.log⟩

theorem record_append (I : Public.Inputs U P) (k : Nat) (s : Public.State U P)
    (rs rw : List (Request U)) :
    record I k s (rs ++ rw) = record I k s rs ++ record I k (feed I k s rs) rw := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => exact congrArg (List.cons _) (ih (I.plain k s r).state)

theorem append (first : Run I k s rs b qs) (second : Run I k b rw d qw) :
    Run I k s (rs ++ rw) d (qs ++ qw) := by
  exact ⟨by rw [feed_append, first.state, second.state],
    by rw [record_append, first.log, first.state, second.log]⟩

end Run

variable (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
    (t : Nat → Bits n) (w : Nat → Bool)

def responses (s : Public.State U P) (j : Nat) : List (Request U) → List (Response U P n)
  | [] => []
  | r :: rs =>
    let a := I.plain k s r
    Public.responseAt out t w j r a :: responses a.state (j+r.cost) rs

theorem responses_append (s : Public.State U P) (j : Nat) (rs rw : List (Request U)) :
    ∃ l, responses I k out t w s j (rs ++ rw) =
      responses I k out t w s j rs ++ responses I k out t w (feed I k s rs) l rw := by
  induction rs generalizing s j with
  | nil => exact ⟨j, rfl⟩
  | cons r rs ih =>
    obtain ⟨l, eq⟩ := ih (I.plain k s r).state (j+r.cost)
    exact ⟨l, congrArg (List.cons _) eq⟩

theorem eval (rs : List (Request U)) (guess : Round.Judge U P n) (s : Public.State U P)
    (j : Nat) (save : Transcript U → T) (h : List (Response U P n)) :
    ((I.script k s j save (perform (fun a ↦ .stop (guess a)) rs h)).fill out).eval
      (Controller.schedule w t) =
    save ⟨Public.graph (feed I k s rs), record I k s rs,
      guess (h ++ responses I k out t w s j rs), false⟩ := by
  induction rs generalizing s j save h with
  | nil => simp only [responses, List.append_nil]; rfl
  | cons r rs ih =>
    rw [perform, Public.Inputs.script, Public.reading_eval, ih]
    have auto : (I.plain k s r).autoWin = false := by cases r <;> rfl
    simp only [Transcript.record, auto, Bool.false_or, record, responses,
      List.append_assoc, List.singleton_append]
    rfl

variable {I k}

theorem Run.eval {rs : List (Request U)} {d : Public.State U P} {qs : List (Query U)}
    (run : Run I k (none, ∅) rs d qs) (guess : Round.Judge U P n) :
    ((I.tree (play rs guess) k).fill out).eval (Controller.schedule w t) =
    ⟨Public.graph d, qs, guess (.inl (.ready I.initial) ::
      responses I k out t w (none, ∅) 0 rs), false⟩ := by
  rw [Public.Inputs.tree, play, Growing.eval, run.state, run.log]
  rfl

variable {Ω : Type} (D : Data U Ω P n) (f : Transform Ω n) (x : Ω)

def output (p : Public.Root U P) : Bits n := f x p.op (D.rootOutput x p)

theorem Run.derived {rs : List (Request U)} {d : Public.State U P} {qs : List (Query U)}
    (run : Run (D.publicInputs x) k (none, ∅) rs d qs) (guess : Round.Judge U P n) :
    Public.visible ((D.derived f).game.run (play rs guess) k w (x,t)) =
    ⟨Public.graph d, qs, guess (.inl (.ready (D.initial x)) ::
      responses (D.publicInputs x) k (output D f x) t w (none, ∅) 0 rs), false⟩ := by
  rw [D.derived_tree]
  exact run.eval (output D f x) t w guess

theorem Run.original {rs : List (Request U)} {d : Public.State U P} {qs : List (Query U)}
    (run : Run (D.publicInputs x) k (none, ∅) rs d qs) (guess : Round.Judge U P n) :
    Public.visible (D.controller.source.game.run (play rs guess) k w (x,t)) =
    ⟨Public.graph d, qs, guess (.inl (.ready (D.initial x)) ::
      responses (D.publicInputs x) k (D.rootOutput x) t w (none, ∅) 0 rs), false⟩ := by
  rw [← D.controller.tree_eval k x (play rs guess) t w, ← Public.mapResult_eval Public.visible,
    ← D.tree_project]
  exact run.eval (D.rootOutput x) t w guess

end Proofs.BeeKEM.Security.Live.Growing
