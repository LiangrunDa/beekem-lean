module

public import Proofs.BeeKEM.Security.Screen

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Screen

open IdealSecret SingleChallenge

variable {U Ω T V : Type} {P : Suite} {n : Nat}

variable (known : P.PK → Bool)

def Listed (zs : List (U × Snapshot U P)) : Prop :=
  ∀ u z, (u,z) ∈ zs → ∀ p ∈ z.held.map Prod.fst, known p = true

theorem listed_append (a b : List (U × Snapshot U P)) :
    Listed known (a ++ b) ↔ Listed known a ∧ Listed known b := by
  simp only [Listed, List.mem_append]
  constructor
  · intro ok
    exact ⟨fun u z m ↦ ok u z (.inl m), fun u z m ↦ ok u z (.inr m)⟩
  · rintro ⟨ha, hb⟩ u z (m|m)
    · exact ha u z m
    · exact hb u z m

variable [DecidableEq U] (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem execute (j : Nat) (s : Archive.Machine U Ω P)
    (a : Strategy U (Archive.Response U P n)) :
    let run := D.controller.source.game.execute k ω w j s
    let ok := Listed known (Archive.snapshotsFrom D k ω w j s a)
    (ok → run (guard known a) = run a) ∧ (¬ok → (run (guard known a)).guess = false) := by
  induction a generalizing j s with
  | stop =>
    exact ⟨fun _ ↦ rfl, fun no ↦ False.elim (no (by simp [Archive.snapshotsFrom, Listed]))⟩
  | ask r next ih =>
    dsimp only
    rw [guard, Game.execute, Game.execute, Archive.snapshotsFrom]
    dsimp only
    rw [listed_append, show ∀ a : Archive.Response U P n,
      Listed known (Archive.snapshotReply r a) ↔ pass known r a = true from fun a ↦
        (pass_iff known r a).symm]
    generalize D.controller.source.game.call k ω s r _ = a
    split
    · rename_i yes
      exact ⟨fun ok ↦ congrArg (fun t ↦ Transcript.record t _ _) ((ih _ _ _).1 ok.2),
        fun no ↦ (ih _ _ _).2 (fun h ↦ no ⟨yes,h⟩)⟩
    · rename_i no
      exact ⟨fun ok ↦ False.elim (no ok.1), fun _ ↦ rfl⟩

theorem run (A : Game.Player U (Archive.Response U P n)) :
    let act := fun B ↦ D.controller.source.game.run B k w ω
    let ok := Listed known (Archive.snapshots D k ω w A)
    (ok → act (player known A) = act A) ∧ (¬ok → (act (player known A)).guess = false) :=
  execute known D k ω w 0 _ (A (D.controller.source.game.init k ω).2)

theorem derived (f : Transform Ω n) (A : Game.Player U (Archive.Response U P n))
    (test : Transcript U → Prop) (positive : ∀ t, test t → t.guess = true)
    (covered : test ((D.derived f).game.run A k w ω) →
      Listed known (Archive.snapshots D k ω w (D.adapt f k ω.1 w A))) :
    test ((D.derived f).game.run A k w ω) ↔
      test ((D.derived f).game.run (player known A) k w ω) := by
  rw [D.adapt_run, D.adapt_run, adapt]
  rw [D.adapt_run] at covered
  have eq := run known D k ω w (D.adapt f k ω.1 w A)
  dsimp only at eq
  by_cases ok : Listed known (Archive.snapshots D k ω w (D.adapt f k ω.1 w A))
  · rw [eq.1 ok]
  · exact iff_of_false (fun accepted ↦ ok (covered accepted))
      (fun accepted ↦ Bool.false_ne_true ((eq.2 ok).symm.trans (positive _ accepted)))

end Proofs.BeeKEM.Security.Live.Screen
