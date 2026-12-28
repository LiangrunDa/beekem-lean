module

public import Proofs.BeeKEM.Security.LiveForkTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Fork

open IdealSecret

variable {P : Suite} {n : Nat}

def recordRead (ask : Bool) (u : Bool) (c e : Nat) : Query Bool :=
  if ask then .challenge u c e else .reveal u c

def choiceLog (a b : Bool) : List (Query Bool) :=
  [.create false 0, .add false true 1, .deliver false 2 true,
   .update false 2, .update true 3, .deliver false 3 true, .deliver true 1 false,
   recordRead a false 3 2, recordRead b true 1 3]

def charge (ask : Bool) := if ask then 1 else 0

theorem choice_safe (k : Nat) (dag : DAG) (a b : Bool) :
    BeePred dag k (choiceLog a b) ∧
      challengeCount (choiceLog a b) = charge a + charge b := by
  cases a <;> cases b <;> exact ⟨by simp [BeePred, choiceLog, recordRead], rfl⟩

def branch (ask : Bool) (p : Public.Root Bool P) (j : Nat)
    (go : Bits n → Public.Program Bool P n (Transcript Bool)) :
    Public.Program Bool P n (Transcript Bool) :=
  if ask then .ask p j go else .reveal p go

def choiceResult (I : Public.Inputs Bool P) (f g h : Judge P n) (a b : Bits n) :
    Transcript Bool :=
  ⟨graph, choiceLog (f (history I)) (g (history I ++ [.inr (some a)])),
    h (history I ++ [.inr (some a), .inr (some b)]), false⟩

variable (I : Public.Inputs Bool P) (k : Nat) (f g h : Judge P n)

theorem replyA (ask : Bool) :
    I.plain k (some (merged I), ∅) (request ask false 3) =
      ⟨(some (merged I), {(false, 3)}), .inr (some (rootA I)), 2, seen, false⟩ := by
  cases ask <;> exact fetchA I

theorem replyB (ask : Bool) :
    I.plain k (some (merged I), {(false, 3)}) (request ask true 1) =
      ⟨(some (merged I), {(true, 1), (false, 3)}), .inr (some (rootB I)), 3, seen, false⟩ := by
  cases ask <;> exact fetchB I

theorem request_cost (ask u : Bool) (c : Nat) :
    (request ask u c).cost = charge ask := by cases ask <;> rfl

theorem request_record {S R : Type} (ans : Answer S R) (ask u : Bool) (c : Nat) :
    (request ask u c).record ans = recordRead ask u c ans.op := by cases ask <;> rfl

theorem read_branch (ask u : Bool) (c j : Nat) (a : Public.Frame Bool P)
    (next : Pair.Response P n → Public.Program Bool P n (Transcript Bool))
    {p : Public.Root Bool P} (hit : a.reply = .inr (some p)) :
    Public.reading (request ask u c) j a next =
      branch ask p j (fun z ↦ next (.inr (some z))) := by
  rw [Public.reading_some _ _ _ _ hit, request_cost]
  cases ask <;> rfl

theorem read_known (ask u : Bool) (c j : Nat) (s : Public.State Bool P)
    (p : Public.Root Bool P) (op : Nat) (seen : View) (flag : Bool)
    (next : Pair.Response P n → Public.Program Bool P n (Transcript Bool)) :
    Public.reading (request ask u c) j ⟨s, .inr (some p), op, seen, flag⟩ next =
      branch ask p j (fun z ↦ next (.inr (some z))) :=
  read_branch _ _ _ _ _ _ rfl

theorem ordinary (r : Request Bool) (j : Nat) (s : Public.State Bool P)
    (ans : Reply Bool P) (op : Nat) (seen : View) (flag : Bool)
    (next : Pair.Response P n → Public.Program Bool P n (Transcript Bool)) :
    Public.reading r j ⟨s, .inl ans, op, seen, flag⟩ next = next (.inl ans) := rfl

theorem choices_program :
    I.tree (adaptive (choices f g h)) k =
      branch (f (history I)) (rootA I) 0 fun a ↦
        branch (g (history I ++ [.inr (some a)])) (rootB I) (charge (f (history I))) fun b ↦
          .stop (choiceResult I f g h a b) := by
  simp only [Public.Inputs.tree, adaptive, choices, Public.Inputs.script, Pair.create_step,
    Pair.add_step, Pair.deliver_step, Pair.update_step, publish_step, receiveB_step,
    receiveA_step, replyA, replyB]
  simp only [read_known, ordinary, request_cost, choiceResult, Transcript.record,
    request_record, ← staged_graph I]
  simp only [Request.cost, Nat.zero_add]
  rfl

def chooseValue (w : Nat → Bool) (t : Nat → Bits n) (ask : Bool) (j : Nat) (real : Bits n) :=
  if ask then (if w j then real else t j) else real

theorem eval_branch (w : Nat → Bool) (t : Nat → Bits n) (out : Public.Root Bool P → Bits n)
    (ask : Bool) (p : Public.Root Bool P) (j : Nat)
    (go : Bits n → Public.Program Bool P n (Transcript Bool)) :
    ((branch ask p j go).fill out).eval (Controller.schedule w t) =
      ((go (chooseValue w t ask j (out p))).fill out).eval (Controller.schedule w t) := by
  cases ask <;> rfl

theorem choices_run {Ω : Type} (D : Data Bool Ω P n)
    (ω : Ω) (t : Nat → Bits n) (w : Nat → Bool) :
    let input := D.publicInputs ω
    let a := chooseValue w t (f (history input)) 0 (secretA D ω)
    let b := chooseValue w t (g (history input ++ [.inr (some a)]))
      (charge (f (history input))) (secretB D ω)
    Public.visible (D.controller.source.game.run (adaptive (choices f g h)) k w (ω, t)) =
      choiceResult input f g h a b := by
  dsimp only
  rw [← D.controller.tree_eval, ← Public.mapResult_eval Public.visible,
    ← D.tree_project, choices_program, eval_branch, eval_branch]
  rfl

end Proofs.BeeKEM.Security.Live.Fork
