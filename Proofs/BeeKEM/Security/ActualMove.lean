module

public import Proofs.BeeKEM.Security.ActualTape

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge

variable {U Ω T V : Type} {P : Suite} {n : Nat}

namespace Public

def onTape (out : Root U P → Bits n) (v : Bits n) (r : Request U) (a : Frame U P) :
    Controller.Reply n (Reply U P) :=
  a.reply.map id (Option.map fun p ↦ if r.cost = 1 then v else out p)

theorem Follows.step (i : Nat) (t y : Nat → Bits n) (dummy z : Bits n)
    (out : Root U P → Bits n) (passed : Bool) (r : Request U) (j : Nat)
    (a : Frame U P) (go : Controller.Reply n (Reply U P) → Program U P n T)
    (h : Follows i t z y passed ((reading r j a go).fill out)) :
    ∃ b, move i t dummy z out passed r a = some (b, onTape out (y j) r a) ∧
      Follows i t z y b ((go (onTape out (y j) r a)).fill out) := by
  cases eq : a.reply with
  | inl =>
    simp only [reading, eq] at h
    exact ⟨passed, by simp [move, onTape, eq], by simpa [onTape, eq] using h⟩
  | inr response =>
    cases response with
    | none =>
      simp only [reading, eq] at h
      exact ⟨passed, by simp [move, onTape, eq], by simpa [onTape, eq] using h⟩
    | some p =>
      rw [reading_some r j a go eq] at h
      by_cases cost : r.cost = 1
      · rw [ite_eq_left cost, Program.fill, Follows] at h
        refine ⟨_, ?_, by simpa [onTape, eq, cost] using h.2.2⟩
        by_cases hit : p.op - 1 = i
        · simp [move, onTape, eq, hit, cost, h.1 hit, h.2.1]
        · simp [move, onTape, eq, cost, hit, omitRoot, h.2.1, ReadTree.cut]
      · rw [ite_eq_right cost, Program.fill, Follows] at h
        exact ⟨passed, by simp [move, eq, onTape, cost, h.1, omitRoot],
          by simpa [onTape, eq, cost] using h.2⟩

end Public

namespace Data

variable [DecidableEq U] (D : Data U Ω P n)

theorem transition_onTape (k : Nat) (y : Nat → Bits n)
    (s : Controller.State U (State U Ω P)) (j : Nat) (r : Request U) (src : D.Sourced s.1) :
    (D.controller.transition k (s.1.seed, y) s j r false).reply =
      Public.onTape (D.rootOutput s.1.seed) (y j) r
        ((D.publicInputs s.1.seed).plain k (project s) r) := by
  have plain := congrArg Answer.reply (D.plain_project s k r src)
  cases r with
  | challenge u c =>
    rw [(D.controller.challenge _ _ _ _ _ _ false).2, ← D.read_project s src u c]
    change Sum.inr (((Public.read (project s) u c).map _).map _) =
      (Sum.inr (Public.read (project s) u c)).map id (Option.map _)
    cases Public.read (project s) u c <;> rfl
  | _ => exact plain.symm

end Data

end Proofs.BeeKEM.Security.Live
