module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckReceiptList

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Recovery

namespace Replies
open Live.Wave
open Check.Receipt (Reflects Walk reply)

variable {U Ω T : Type} {P : Suite} {n : Nat} [DecidableEq U]
    (out : Public.Root U P → Bits n) (p : ReadTree.Policy (Bits n))
    (I : Public.Inputs U P) (k : Nat)

def answers (s : Public.State U P) (j : Nat) : List (Request U) → List (Response U P n)
  | [] => []
  | r :: rs =>
    let a := I.plain k s r
    reply out p j r a :: answers a.state (j+r.cost) rs

theorem reflect (s : Public.State U P) (j : Nat) (rs : List (Request U)) :
    List.Forall₂ (Reflects out p)
      (Check.Receipt.list (Pack.Syntax.state s) s.2 j rs) (answers out p I k s j rs) := by
  induction rs generalizing s j with
  | nil => exact .nil
  | cons r rs ih =>
    obtain ⟨eq,ok⟩ := Check.Receipt.agree out p I k s j r
    simp only [answers,Check.Receipt.list,Check.Eval.step_eq,Pack.Syntax.next I k,eq]
    exact .cons ok (ih _ _)

theorem execute (a : Strategy U (Response U P n)) (st : Public.State U P) (j : Nat)
    (save : Transcript U → T) :
    ∃ rs b, Walk a rs (answers out p I k st j rs) b ∧
      ((I.script k st j save a).fill out).eval p =
        save {Check.Eval.run (Pack.Syntax.state st) rs with guess := b} := by
  induction a generalizing st j save with
  | stop b =>
    refine ⟨[],b,.stop b,?_⟩
    rw [Check.Eval.run,Pack.Syntax.dag_project]
    rfl
  | ask r go ih =>
    rw [Public.Inputs.script]
    dsimp only
    rw [Check.Receipt.reading]
    let a := I.plain k st r
    let y := reply out p j r a
    obtain ⟨rs,b,path,h⟩ := ih y a.state (j+r.cost) (fun t ↦ save (t.record r a))
    refine ⟨r :: rs,b,Walk.ask y path,h.trans ?_⟩
    rw [Check.Eval.run,Check.Eval.step_eq,Pack.Syntax.next I k,← Pack.Syntax.actual_record I k]
    rfl

theorem run (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (x : Ω) (y : Nat → Bits n) (w : Nat → Bool) (A : Game.Player U (Response U P n)) :
    let out := fun r : Public.Root U P ↦ f x r.op (D.rootOutput x r)
    let p := Controller.schedule w y
    ∃ rs b, Walk (A (.inl (.ready (D.initial x)))) rs
      (answers out p (D.publicInputs x) k (none,∅) 0 rs) b ∧
      Public.visible ((D.derived f).game.run A k w (x,y)) =
        {Check.Eval.run none rs with guess := b} := by
  rw [D.derived_tree]
  exact execute _ _ (D.publicInputs x) k _ (none,∅) 0 id

theorem start (p' : ReadTree.Policy (Bits n)) (s : Public.State U P)
    (j : Nat) (pre rest : List (Request U)) (ok : ∀ r ∈ pre, Request.cost r = 0) :
    (answers out p I k s j (pre ++ rest)).take pre.length = answers out p' I k s j pre := by
  induction pre generalizing s j with
  | nil => rfl
  | cons r rs ih =>
    have zero := ok r List.mem_cons_self
    have same (a : Public.Frame U P) : reply out p j r a = reply out p' j r a := by
      simp only [reply,zero,Nat.zero_ne_one,↓reduceIte]
    rw [List.cons_append,List.length_cons,answers,answers]
    dsimp only
    rw [List.take_succ_cons,same,ih _ _ (fun b mem ↦ ok b (List.mem_cons_of_mem _ mem))]

end Replies

end Recovery

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
