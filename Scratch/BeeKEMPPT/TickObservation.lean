import Scratch.BeeKEMPPT.TickTree

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.TickTree

open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open Batch.Path (diff)
open scoped ENNReal

section
variable {U R X Ω : Type}

/-- The list is in reverse chronological order. No hidden protocol field is inserted. -/
abbrev Observation (U R : Type) := R × List (Request U × R) × Bool

def testTree (f : Observation U R → Bool) (y : R) (l : List (Request U × R)) :
    Strategy U R → Strategy U R
  | .stop b => .stop (f (y,l,b))
  | .ask r next => .ask r fun a ↦ testTree f y ((r,a)::l) (next a)

def test (A : Game.Player U R) (f : Observation U R → Bool) : Game.Player U R :=
  fun y ↦ testTree f y [] (A y)

theorem testTree_within (f : Observation U R → Bool) (y : R) (l : List (Request U × R))
    {s : Strategy U R} {n : ℕ} (ok : s.Within n) :
    (testTree f y l s).Within n := by
  induction s generalizing l n with
  | stop => trivial
  | ask r next ih =>
    cases n with
    | zero => contradiction
    | succ n => exact fun a ↦ ih a _ (ok a)

theorem test_bound (A : Game.Player U R) (f : Observation U R → Bool)
    {n : ℕ} (ok : Game.QueryBound A n) : Game.QueryBound (test A f) n :=
  fun y ↦ testTree_within f y [] (ok y)

variable (G : Game U Ω X R) (k : ℕ) (ω : Ω) (w : ℕ → Bool)

def trace (y : R) (l : List (Request U × R)) (j : ℕ) (st : X) :
    Strategy U R → Observation U R
  | .stop b => (y,l,b)
  | .ask r next =>
    let a := G.call k ω st r (if r.cost = 0 then none else some (w j))
    trace y ((r,a.reply)::l) (j+r.cost) a.state (next a.reply)

def observe (A : Game.Player U R) : Observation U R :=
  let start := G.init k ω
  trace G k ω w start.2 [] 0 start.1 (A start.2)

theorem exact_trace (f : Observation U R → Bool) (y : R)
    (l : List (Request U × R)) (j : ℕ) (st : X) (s : Strategy U R) :
    G.execute k ω w j st (testTree f y l s) =
      { G.execute k ω w j st s with guess := f (trace G k ω w y l j st s) } := by
  induction s generalizing l j st with
  | stop => rfl
  | ask r next ih =>
    simp only [testTree,Game.execute,trace,ih,Transcript.record]

theorem exact_run (f : Observation U R → Bool) (A : Game.Player U R) :
    G.run (test A f) k w ω =
      { G.run A k w ω with guess := f (observe G k ω w A) } :=
  exact_trace G k ω w f _ _ _ _ _

theorem accept (f : Observation U R → Bool) (A : Game.Player U R) :
    Game.Accept k true (G.run (test A f) k w ω) ↔
      (let t := G.run A k w ω
       BeePred t.dag k t.log ∧ f (observe G k ω w A) = true) := by
  rw [exact_run]
  rfl

end
end Proofs.BeeKEM.Security.PPT.Frontier.Fields.TickTree
