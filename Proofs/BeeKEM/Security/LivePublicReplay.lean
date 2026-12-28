module

public import Proofs.BeeKEM.Security.LivePublicRoute

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat} {T : Type}

namespace Public.Inputs

variable (I : Inputs U P) (k i : Nat) (t : Nat → Bits n) (dummy z : Bits n)
  (out : Root U P → Bits n)

def execute (passed : Bool) (s : Public.State U P) :
    Strategy U (Controller.Reply n (Reply U P)) → Option (Transcript U)
  | .stop b => if passed then some ⟨graph s, [], b, false⟩ else none
  | .ask r next =>
    let a := I.plain k s r
    (move i t dummy z out passed r a).bind fun b ↦
      (execute b.1 a.state (next b.2)).map fun tr ↦ tr.record r a

variable (passed : Bool) (s : Public.State U P)
  (a : Strategy U (Controller.Reply n (Reply U P)))

theorem execute_eq (j : Nat) (save : Transcript U → T) :
    observe i t z passed ((I.script k s j save a).fill (omitRoot i dummy out)) =
      (I.execute k i t dummy z out passed s a).map save := by
  induction a generalizing j s passed save with
  | stop b =>
    cases passed <;> rfl
  | ask r next ih =>
    rw [script, execute]
    dsimp only
    rw [observe_reading]
    cases move i t dummy z out passed r (I.plain k s r) with
    | none => rfl
    | some b =>
      dsimp only [Option.bind_some]
      rw [ih, Option.map_map]
      rfl

def select (other : ∀ p : Public.Root U P, p.op - 1 ≠ i → Bits n)
    (A : Game.Player U (Controller.Reply n (Reply U P))) : Option (Transcript U) :=
  I.execute k i t dummy z (offTarget i dummy other) false (none, ∅)
    (A (.inl (.ready I.initial)))

theorem select_eq (A : Game.Player U (Controller.Reply n (Reply U P))) :
    I.select k i t dummy z (fun p _ ↦ out p) A =
      (((I.tree A k).fill (omitRoot i dummy out)).continuation i t).map (fun next ↦ next z) := by
  rw [select, offTarget_eq]
  have h := I.execute_eq k i t dummy z (omitRoot i dummy out) false (none, ∅)
    (A (.inl (.ready I.initial))) 0 id
  have idem : omitRoot i dummy (omitRoot i dummy out) = omitRoot i dummy out := by
    funext p
    unfold omitRoot
    split <;> rfl
  rw [idem, Option.map_id] at h
  exact h.symm

variable (J : Inputs U P) (other : Root U P → Bits n)

def Along (b : Bool) (q : Public.State U P) :
    Strategy U (Controller.Reply n (Reply U P)) → Prop
  | .stop _ => True
  | .ask r next =>
    let ans := I.plain k q r
    I.Needs J k q.1 r ∧ NeedsRoot i out other r ans ∧
      ∀ c, move i t dummy z out b r ans = some c → Along c.1 ans.state (next c.2)

theorem execute_congr
    (same : I.Along k i t dummy z out J other passed s a) :
    I.execute k i t dummy z out passed s a = J.execute k i t dummy z other passed s a := by
  induction a generalizing s passed with
  | stop => rfl
  | ask r next ih =>
    obtain ⟨localEq, rootEq, tail⟩ := same
    have step := I.plain_eq J (s := s) localEq
    have response := move_eq i t dummy z out passed rootEq
    rw [execute, execute]
    dsimp only
    rw [← step, ← response]
    cases eq : move i t dummy z out passed r (I.plain k s r) with
    | none => rfl
    | some b =>
      dsimp only [Option.bind_some]
      rw [ih _ _ _ (tail _ eq)]

theorem select_congr (A : Game.Player U (Controller.Reply n (Reply U P)))
    (start : A (.inl (.ready I.initial)) = A (.inl (.ready J.initial)))
    (same : I.Along k i t dummy z out J other false (none, ∅)
      (A (.inl (.ready I.initial)))) :
    I.select k i t dummy z (fun p _ ↦ out p) A =
      J.select k i t dummy z (fun p _ ↦ other p) A := by
  have eq (X : Inputs U P) (f : Public.Root U P → Bits n) :
      X.select k i t dummy z (fun p _ ↦ f p) A =
        X.execute k i t dummy z f false (none, ∅) (A (.inl (.ready X.initial))) := by
    rw [X.select_eq]
    have h := X.execute_eq k i t dummy z f false (none, ∅)
      (A (.inl (.ready X.initial))) 0 id
    rw [Option.map_id] at h
    exact h
  rw [eq, eq, ← start]
  exact I.execute_congr k i t dummy z out _ _ _ J other same

end Public.Inputs

namespace Data

variable (D : Data U Ω P n) (ω : Ω) (k : Nat)
  (A : Game.Player U (Controller.Reply n (Reply U P))) (i : Nat) (t : Nat → Bits n)
  (dummy z : Bits n)

theorem select_real :
    (D.publicInputs ω).select k i t dummy z (fun p _ ↦ D.rootOutput ω p) A =
      ((D.controller.tree A k ω).continuation i t).map (fun next ↦ Public.visible (next z)) := by
  rw [Public.Inputs.select_eq, D.public_continuation, Option.map_map]
  rfl

theorem select_accept :
    (∃ tr, (D.publicInputs ω).select k i t dummy z (fun p _ ↦ D.rootOutput ω p) A = some tr ∧
      Game.Accept k true tr) ↔ Public.accept k z ((D.controller.tree A k ω).continuation i t) := by
  rw [D.select_real]
  cases (D.controller.tree A k ω).continuation i t <;>
    simp [Public.accept, Game.Accept, Public.visible]

theorem replay_accept (J : Public.Inputs U P) (other : Public.Root U P → Bits n)
    (start : A (.inl (.ready (D.initial ω))) = A (.inl (.ready J.initial)))
    (same : (D.publicInputs ω).Along k i t dummy z (D.rootOutput ω) J other false (none, ∅)
      (A (.inl (.ready (D.initial ω))))) :
    (∃ tr, J.select k i t dummy z (fun p _ ↦ other p) A = some tr ∧ Game.Accept k true tr) ↔
      Public.accept k z ((D.controller.tree A k ω).continuation i t) := by
  rw [← (D.publicInputs ω).select_congr k i t dummy z (D.rootOutput ω) J other A start same]
  exact D.select_accept ω k A i t dummy z

end Data
end Proofs.BeeKEM.Security.Live
