module

public import Proofs.BeeKEM.Security.LiveGuardReal
public import Proofs.BeeKEM.Security.ActualRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open SingleChallenge IdealSecret

variable {U Ω T : Type} {P : Suite} {n k i j : Nat}

namespace Public

theorem locate_step {t : Nat → Bits n} {dummy z : Bits n} {out : Root U P → Bits n}
    {p : Root U P} {r : Request U} {a : Frame U P} {v : Controller.Reply n (Reply U P)}
    {b : Bool} {go : Controller.Reply n (Reply U P) → Program U P n T}
    (step : move i t dummy z out false r a = some (b, v))
    (hit : (reading r j a go).locate i (fun p _ ↦ out p) t = some p) :
    (r.cost = 1 ∧ a.reply = .inr (some p)) ∨
      (b = false ∧ (go v).locate i (fun p _ ↦ out p) t = some p) := by
  cases eq : a.reply with
  | inl =>
    simp only [move, eq, Option.some.injEq, Prod.mk.injEq] at step
    obtain ⟨rfl, rfl⟩ := step
    exact .inr ⟨rfl, by simpa [reading, eq] using hit⟩
  | inr reply =>
    cases reply with
    | none =>
      simp only [move, eq, Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      exact .inr ⟨rfl, by simpa [reading, eq] using hit⟩
    | some q =>
      rw [reading_some _ _ _ _ eq] at hit
      by_cases target : q.op - 1 = i
      · by_cases cost : r.cost = 1
        · simp [cost, Program.locate, target] at hit
          subst q
          exact .inl ⟨cost, rfl⟩
        · simp [move, eq, target, cost] at step
      · simp only [move, eq, target, false_and, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl⟩ := step
        right
        refine ⟨rfl, ?_⟩
        by_cases cost : r.cost = 1 <;>
          simpa [cost, target, omitRoot, Program.locate] using hit

end Public

namespace Data

variable [DecidableEq U]

structure ChallengeAt (D : Data U Ω P n) (x : Ω) (p : Public.Root U P)
    (y : Sample U P) (qs : List (Query U)) : Prop where
  present : p.op ∈ y.seen
  up : y.ops p.op = .update p.author (D.tape x p.author p.op)
  tree : p.tree = y.net.materialize (y.net.dag.past p.op)
  queried : ∃ c, Query.challenge p.author c p.op ∈ qs

variable {D : Data U Ω P n} {x : Ω} {st : Controller.State U (State U Ω P) × Nat}
    {ω : Coins Ω (Bits n)} {w : Nat → Bool} {t : Nat → Bits n} {dummy z : Bits n}
    {a : Strategy U (Controller.Reply n (Reply U P))} {p : Public.Root U P}
    {A : Game.Player U (Controller.Reply n (Reply U P))}

theorem ChallengeAt.cons {y : Sample U P} {qs : List (Query U)}
    (h : D.ChallengeAt x p y qs) (q : Query U) : D.ChallengeAt x p y (q :: qs) :=
  { h with queried := h.queried.imp fun _ mem ↦ List.mem_cons_of_mem _ mem }

theorem challenge_read {s : Controller.State U (State U Ω P)} {u : U} {c : Nat}
    {y : Sample U P} {qs : List (Query U)}
    (src : D.Sourced s.1) (seed : s.1.seed = x)
    (pr : Public.read (project s) u c = some p)
    (later : Extends (D.sample s.1) y)
    (log : Query.challenge u c (D.controller.fetch s u c).op ∈ qs) :
    D.ChallengeAt x p y qs := by
  have got : D.controller.read s u c = some (D.rootOutput x p) := by
    rw [← D.read_project s src, pr, seed, Option.map_some]
  obtain ⟨r, hr, owner, op, seen, tree, _⟩ := D.root_hit s src got
  obtain rfl : p = r := Option.some.inj (pr.symm.trans hr)
  obtain ⟨_, m, τ, idx, _, up, _⟩ := Controller.read_iff.mp got
  have eq : p.op = m := by simpa [Controller.fetch, idx] using op
  subst m
  have tape := src.action p.op seen
  change (D.sample s.1).ops p.op = .update u τ at up
  rw [up, seed] at tape
  change τ = D.tape x u p.op at tape
  subst u
  exact ⟨(later.retained _ seen).1, by rw [later.op _ seen, up, tape],
    tree.trans (later.tree _ seen).symm, c, by rw [op]; exact log⟩

theorem SameMoves.challenge_from
    (same : D.SameMoves k i t dummy z (D.rootOutput ω.1) ω w j st false a)
    (src : D.Sourced st.1.1) (seed : st.1.1.seed = ω.1)
    {save : Transcript U → T}
    (located : ((D.publicInputs ω.1).script k (project st.1) j save a).locate i
      (fun p _ ↦ D.rootOutput ω.1 p) t = some p) :
    D.ChallengeAt ω.1 p (D.sample (D.controller.source.game.finish k ω w j st a).1.1)
      (D.controller.source.game.execute k ω w j st a).log := by
  induction a generalizing st j save with
  | stop => contradiction
  | ask r next ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r v
    have step := D.call_progress k ω st r v
    obtain ⟨b, move, rest⟩ := same
    rw [Public.Inputs.script] at located
    dsimp only at located
    rcases Public.locate_step move located with ⟨cost, reply⟩ | ⟨rfl, tail⟩
    · have later := step.trans (D.finish_progress k ω w (j+r.cost) ans.state (next ans.reply))
      cases r with
      | challenge u c =>
        apply challenge_read (s := st.1) (u := u) (c := c) src seed
          (Sum.inr.inj reply) later.extendsSample
        rw [Game.execute, Transcript.record, List.mem_cons]
        left
        simp only [Request.record, Request.cost]
        cases w j <;> rfl
      | _ => contradiction
    · rw [D.call_state k ω st r v src seed] at tail
      exact (ih ans.reply rest (step.sourced src) (step.seed.trans seed) tail).cons _

theorem LinesUp.challenge (same : D.LinesUp k i t dummy z (D.rootOutput ω.1) ω w A)
    (located : D.targetRoot ω.1 k A i t = some p) :
    D.ChallengeAt ω.1 p (D.controller.final A k w ω)
      (D.controller.source.game.run A k w ω).log :=
  SameMoves.challenge_from (save := id) same (D.empty_sourced ω.1) rfl located

theorem actual_target (D : Data U Ω P n) (k i : Nat) (t : Nat → Bits n) (dummy z : Bits n)
    (A : Game.Player U (Controller.Reply n (Reply U P))) (x : Ω)
    {a : Bits n → Transcript U} (hit : (D.controller.tree A k x).continuation i t = some a)
    (located : D.targetRoot x k A i t = some p) :
    ∃ y : Nat → Bits n, D.LinesUp k i t dummy z (D.rootOutput x) (x, y) (fun _ ↦ false) A ∧
      D.controller.source.game.run A k (fun _ ↦ false) (x, y) = a z ∧
      D.ChallengeAt x p (D.controller.final A k (fun _ ↦ false) (x, y)) (a z).log := by
  obtain ⟨y, same, run⟩ := D.actual_run k i t dummy z A x hit
  have info := LinesUp.challenge (D := D) (ω := (x,y)) (p := p) same located
  rw [run] at info
  exact ⟨y, same, run, info⟩

end Data
end Proofs.BeeKEM.Security.Live
