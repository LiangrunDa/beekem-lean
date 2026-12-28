module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmPlayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n q h d : Nat} {a : User m}

variable (I : Public.Inputs (User m) P) (k : Nat) (a : User m) (vote : Bool → Bool)

def held : Reports P := fun j ↦ (I.snapshot (some (solo I a j)) k a).held

def state (d : Nat) : Public.State (User m) P := (some (solo I a d), ∅)

theorem step (d : Nat) :
    (I.plain k (state I a d) (.update a)).state = state I a (d+1) :=
  (Growing.update I k ∅ (solo_leader I a d).member).state

variable {T : Type} (save : Transcript (User m) → T)
    (go go' : Response (User m) P (n+1) → Response (User m) P (n+1) →
      Strategy (User m) (Response (User m) P (n+1)))

theorem pair (d : Nat)
    (same : ∀ y z, inspect z = held I k a (d+1) → ∀ save : Transcript (User m) → T,
      I.script k (state I a (d+1)) 0 save (go y z) =
        I.script k (state I a (d+1)) 0 save (go' y z)) :
    I.script k (state I a d) 0 save (.ask (.update a) fun y ↦ .ask (.compromise a) (go y)) =
      I.script k (state I a d) 0 save (.ask (.update a) fun y ↦ .ask (.compromise a) (go' y)) := by
  rw [Public.Inputs.script, Public.Inputs.script]
  dsimp only [Public.reading, Public.Inputs.plain]
  have advance :
      ((I.process k (state I a d).1 (.update a)).state, (state I a d).2) = state I a (d+1) :=
    step I k a d
  rw [advance]
  rw [Public.Inputs.script, Public.Inputs.script]
  exact same _ (.inl (.snapshot (I.snapshot (some (solo I a (d+1))) k a))) rfl _

variable {a}

theorem Rule.script (r : Rule P a) (d : Nat) (hs : List (Response (User m) P (n+1))) :
    I.script k (state I a (d+1)) 0 save (r.run vote d hs) =
      I.script k (state I a (d+1)) 0 save
        ((Rule.resolve (held I k a) r d).tail vote d hs) := by
  induction r generalizing d hs save with
  | finish => rfl
  | again next ih =>
    let read := held I k a
    let out := Rule.resolve read (next (read (d+2))) (d+1)
    have lt : d < out.early := Rule.early _ _ _
    rw [Rule.run, Rule.resolve]
    change _ = I.script k _ 0 save (perform _ (out.rest d) hs)
    rw [out.next lt, perform]
    simp only [perform, List.append_assoc, List.cons_append, List.nil_append]
    apply pair
    intro y z eq keep
    rw [eq]
    exact ih _ keep (d+1) _

def selected (plan : Policy P a) := outcome plan I.initial (held I k a)

theorem tree (plan : Policy P a) (fits : Fits q plan) (n : Nat) :
    let s := selected I k plan
    I.tree (player n plan vote) k =
      I.tree ((s.stage.run P n vote).player (q+1)) k := by
  let s := selected I k plan
  have ok : s.stage.budget ≤ q := covered _ _ _ fits
  dsimp only
  rw [s.compiled P n vote ok, Public.Inputs.tree, Public.Inputs.tree, s.initial]
  simp only [player, perform]
  rw [Public.Inputs.script, Public.Inputs.script]
  dsimp only [Public.reading, Public.Inputs.plain]
  apply pair I k a _ _ _ 0
  intro y z eq keep
  rw [eq]
  exact Rule.script I k vote keep _ 0 _

variable {Ω : Type} (D : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1))
    (x : Ω) (t : Nat → Bits (n+1)) (w : Nat → Bool)

theorem same_run (plan : Policy P a) (fits : Fits q plan) :
    let s := selected (D.publicInputs x) k plan
    Public.visible ((D.derived f).game.run (player n plan vote) k w (x,t)) =
      Public.visible ((D.derived f).game.run ((s.stage.run P n vote).player (q+1)) k w (x,t)) := by
  dsimp only
  rw [D.derived_tree, D.derived_tree]
  exact congrArg (fun z : Public.Program (User m) P (n+1) (Transcript (User m)) ↦
    (z.fill (fun p ↦ f x p.op (D.rootOutput x p))).eval (Controller.schedule w t))
    (tree _ _ _ plan fits _)

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm
