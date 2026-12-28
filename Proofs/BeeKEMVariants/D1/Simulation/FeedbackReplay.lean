module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackPayload

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

open Stage D1Wire
noncomputable section

variable {α β γ : Type} {q : Fin Q} {req : Request (Fin M)}

structure Log (Q M : ℕ) where
  idx : Stage.Index Q M
  site : Fin M → Head.State (Fin M) Unit

def beginLog (Q : ℕ) (anchor : Fin M) : Log Q M :=
  ⟨Stage.Index.start Q anchor,fun _ ↦ Head.State.empty⟩

def advance (s : Log Q M) (q : Fin Q) (r : Request (Fin M)) : Log Q M :=
  ⟨s.idx.next q (.inr r),
    fun x ↦ Head.Trace.advance (Meta.token M) x s.idx.state r (s.site x)⟩

def replay (Q : ℕ) (anchor : Fin (M+1)) (xs : List Word) : Log Q (M+1) :=
  (xs.foldl (fun u x ↦ (u.1 + 1, if h : u.1 < Q then
    advance u.2 ⟨u.1,h⟩ (Machine.candidate M x) else u.2))
      ((0,beginLog Q anchor) : ℕ × Log Q (M+1))).2

variable (tr : Trace Q M α β γ A)

def publicLog (n : ℕ) : Log Q M :=
  ⟨tr.base n,fun x ↦ Head.Trace.endpoint (Meta.token M) x tr.anchor (Meta.requests tr n)⟩

theorem public_start : publicLog tr 0 = beginLog Q tr.anchor := by
  simp only [publicLog,Trace.base,tr.start]
  rfl

theorem public_next (cmd : tr.cmd q = .inr req) :
    advance (publicLog tr q.val) q req = publicLog tr (q.val+1) := by
  unfold advance publicLog
  dsimp only
  rw [← tr.old,tr.ending,Trace.after,cmd]
  congr 1
  exact funext fun x ↦ (Meta.step_station tr cmd x).symm

theorem no_restart {b : Bool} (halt : tr.cmd q = .inl b)
    (next : q.val+1 < Q) : tr.cmd ⟨q.val+1,next⟩ = .inl b := by
  let t : Fin Q := ⟨q.val+1,next⟩
  have eq := (tr.same t).2.1
  change (tr.app t).localState = (tr.step (q.val+1)).value.app.localState at eq
  rw [tr.last] at eq
  change tr.client.move (tr.app t).localState = _
  dsimp only [settled,conclude] at eq
  rw [show command tr.client (tr.app q) = .inl b from halt] at eq
  rw [eq]
  exact halt

theorem all_before (cmd : tr.cmd q = .inr req) :
    ∀ i : Fin Q, i.val ≤ q.val → ∃ r, tr.cmd i = .inr r := by
  intro i le
  cases hi : tr.cmd i with
  | inr u => exact ⟨u,rfl⟩
  | inl b =>
    have forced (n : ℕ) (first : i.val ≤ n) (bound : n < Q) : tr.cmd ⟨n,bound⟩ = .inl b := by
      induction n,first using Nat.le_induction with
      | base => exact hi
      | succ n _ ih => exact no_restart tr (q := ⟨n,by omega⟩) (ih (by omega)) bound
    have late := forced q.val le q.isLt
    change tr.cmd q = _ at late
    rw [cmd] at late
    contradiction

variable (run : Trace Q (M+1) α β γ A)

private theorem replay_core (n : ℕ) (le : n ≤ Q)
    (calls : ∀ i : Fin Q, i.val < n → ∃ r, run.cmd i = .inr r) :
    ((Meta.requests run n).map requestCode).foldl
      (fun u x ↦ (u.1 + 1, if h : u.1 < Q then
        advance u.2 ⟨u.1,h⟩ (Machine.candidate M x) else u.2))
      ((0,beginLog Q run.anchor) : ℕ × Log Q (M+1)) = (n,publicLog run n) := by
  induction n with
  | zero => rw [public_start]; rfl
  | succ n ih =>
    let i : Fin Q := ⟨n,le⟩
    obtain ⟨r,cmd⟩ := calls i (Nat.lt_succ_self _)
    rw [Meta.requests,dite_eq_left (show n < Q from le),show run.cmd ⟨n,le⟩ = _ from cmd,
      List.map_append,List.foldl_append,ih (by omega) (fun j h ↦ calls j (by omega))]
    simp only [List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,
      dite_eq_left (show n < Q from le)]
    rw [Machine.candidate_requestCode r,public_next run (q:=i) cmd]

theorem replay_before {u : Request (Fin (M+1))} (cmd : run.cmd q = .inr u) :
    replay Q run.anchor ((Meta.requests run q.val).map requestCode) = publicLog run q.val :=
  congrArg Prod.snd (replay_core run q.val q.isLt.le
    (fun j h ↦ all_before run cmd j h.le))

theorem replay_after {u : Request (Fin (M+1))} (cmd : run.cmd q = .inr u) :
    replay Q run.anchor ((Meta.requests run (q.val+1)).map requestCode) =
      publicLog run (q.val+1) :=
  congrArg Prod.snd (replay_core run (q.val+1) q.isLt
    (fun j h ↦ all_before run cmd j (Nat.le_of_lt_succ h)))

end

end BeeKEMVariants.Dynamic.Feedback
