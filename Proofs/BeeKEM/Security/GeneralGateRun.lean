module

public import Proofs.BeeKEM.Security.GeneralGate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Gate

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
  (check : Nat → P.PK → Bool) (D : Data U Ω P n) (k : Nat)
  (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem issue (st : Archive.Machine U Ω P) (u : U) :
    let a := D.controller.source.game.call k ω st (.update u) none
    Passed check (D.sample a.state.1.1) → pass check (.update u) a.reply = true := by
  rcases st with ⟨⟨⟨seed, _ | g⟩, used⟩, j⟩
  · exact fun _ ↦ rfl
  · let a := (D.transition k ⟨seed, some g⟩ (.update u)).answer
    change Passed check (D.sample a.state) →
      pass (n := n) check (.update u) (.inl a.reply) = true
    unfold a
    erw [Data.transition, Data.issue]
    split
    · let action := Action.update u (D.tape seed u g.rank)
      let m := ((g.tree u).plan g.whole.keys u (D.tape seed u g.rank)).path
      have msg : (g.network action).msg g.rank = .update u m ((g.tree u).direct u) :=
        g.msg_new action
      intro ok
      change (match (g.network action).msg g.rank with
        | .update _ path _ => inspect check g.rank path
        | _ => true) = true
      rw [msg]
      exact (inspect_iff check _ _).mpr (ok g.rank (Finset.mem_insert_self ..) _ _ _ msg)
    · exact fun _ ↦ rfl

theorem step (j : Nat) (st : Archive.Machine U Ω P) (r : Request U) :
    let a := D.controller.source.game.call k ω st r (if r.cost = 0 then none else some (w j))
    Passed check (D.sample a.state.1.1) → pass check r a.reply = true := by
  cases r with
  | update u => exact issue check D k ω st u
  | _ => exact fun _ ↦ rfl

theorem execute (j : Nat) (s : Archive.Machine U Ω P)
    (a : Strategy U (Archive.Response U P n)) :
    let run := D.controller.source.game.execute k ω w j s
    let zs := Archive.snapshotsFrom D k ω w j s
    let y := D.sample (D.controller.source.game.finish k ω w j s a).1.1
    (run (guard check a) = run a ∧ zs (guard check a) = zs a) ∨
      (¬ Passed check y ∧ (run (guard check a)).guess = false) := by
  induction a generalizing j s with
  | stop => exact .inl ⟨rfl, rfl⟩
  | ask r next ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω s r v
    have later := D.finish_progress k ω w (j + r.cost) ans.state (next ans.reply)
    dsimp only
    rw [guard, Game.execute, Game.execute, Archive.snapshotsFrom, Archive.snapshotsFrom,
      Game.finish]
    dsimp only
    by_cases ok : pass check r ans.reply = true
    · rw [ite_eq_left ok]
      rcases ih ans.reply (j + r.cost) ans.state with ⟨run, zs⟩ | ⟨bad, final⟩
      · exact .inl ⟨congrArg (fun t ↦ Transcript.record t r ans) run,
          congrArg (Archive.snapshotReply r ans.reply ++ ·) zs⟩
      · exact .inr ⟨bad, final⟩
    · rw [ite_eq_right ok]
      refine .inr ⟨fun all ↦ ok (step check D k ω w j s r ?_), rfl⟩
      intro i hi u m ds eq
      obtain ⟨mem, same⟩ := later.extendsSample.retained _ hi
      exact all i mem u m ds (same.trans eq)

theorem run (A : Game.Player U (Archive.Response U P n)) :
    let act := fun B ↦ D.controller.source.game.run B k w ω
    let zs := Archive.snapshots D k ω w
    (act (player check A) = act A ∧ zs (player check A) = zs A) ∨
      (¬ Passed check (D.controller.final A k w ω) ∧ (act (player check A)).guess = false) :=
  execute check D k ω w 0 _ (A (D.controller.source.game.init k ω).2)

variable (f : Transform Ω n) (A : Game.Player U (Archive.Response U P n))

theorem aligned :
    let act := fun B ↦ (D.derived f).game.run B k w ω
    let zs := fun B ↦ Archive.snapshots D k ω w (D.adapt f k ω.1 w B)
    (act (player check A) = act A ∧ zs (player check A) = zs A) ∨
      (¬ Passed check (D.derivedFinal f A k w ω) ∧ (act (player check A)).guess = false) := by
  dsimp only
  rw [D.adapt_run, D.adapt_run, D.adapt_final, adapt]
  exact run check D k ω w _

theorem positive (hit : ((D.derived f).game.run (player check A) k w ω).guess = true) :
    (D.derived f).game.run (player check A) k w ω = (D.derived f).game.run A k w ω ∧
      Archive.snapshots D k ω w (D.adapt f k ω.1 w (player check A)) =
        Archive.snapshots D k ω w (D.adapt f k ω.1 w A) :=
  (aligned check D k ω w f A).resolve_right fun h ↦ Bool.false_ne_true (h.2.symm.trans hit)

theorem derived (test : Transcript U → Prop) (pos : ∀ t, test t → t.guess = true)
    (covered : test ((D.derived f).game.run A k w ω) → Passed check (D.derivedFinal f A k w ω)) :
    test ((D.derived f).game.run A k w ω) ↔
      test ((D.derived f).game.run (player check A) k w ω) := by
  rcases aligned check D k ω w f A with ⟨same, _⟩ | ⟨bad, no⟩
  · exact iff_of_eq (congrArg test same.symm)
  · exact iff_of_false (fun accepted ↦ bad (covered accepted))
      (fun accepted ↦ Bool.false_ne_true (no.symm.trans (pos _ accepted)))

end Proofs.BeeKEM.Security.Live.Gate
