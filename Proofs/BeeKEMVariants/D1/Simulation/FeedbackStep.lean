module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackCore

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

namespace Core
open Stage
variable {α β γ : Type}

def recorded (Q : ℕ) (s : Ledger.State (Fin M)) := D1Logic.code Q s.owner s.hist

variable (tr : Trace Q (M+1) α β γ A) (f : Front) (cache : ℕ → Word)

structure Shadow : Prop where
  first : f.start (M+1) = cache 0
  room : ∀ n, n ≤ Q → (cache n).length ≤ f.limit (M+1) Q
  step : ∀ (q : Fin Q) (r : Request (Fin (M+1))), tr.cmd q = .inr r →
    f.step (M+1) Q (recorded Q (tr.idx q).state) (recorded Q (tr.base (q.val+1)).state)
      (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q))) (cache q.val) = cache (q.val+1)

def code (i : ℕ) (d : Word) :=
  save i (D1Logic.encode Q (tr.base i).state) (Flat.book Q (tr.base i).book) d (cache i)

def result (q : Fin Q) := D1Port.decisionCode ((tr.idx q).plan (tr.cmd q))

theorem decision_length {s : Ledger.State (Fin (M+1))}
    (le : s.hist.rank ≤ Q+2) (r : Request (Fin (M+1))) :
    (D1Port.decisionCode (Ledger.plan s r)).length ≤ 10*M+Q+32 := by
  rw [← D1Logic.decision_eq]
  cases e : Ledger.plan s r with
  | receive x i =>
    have := D1Logic.Small.view le i (Ledger.receive_origin e).2.2.1
    simp only [D1Logic.decision,D1Logic.mark,TreeStack.size_pair,unaryWord_length]
    omega
  | ask b i =>
    have := D1Logic.Small.view le i (Ledger.ask_seen e)
    cases b <;> simp only [D1Logic.decision,D1Logic.mark,TreeStack.size_pair,unaryWord_length,
      Bool.false_eq_true,↓reduceIte] <;> omega
  | publish a =>
    have h := D1Logic.ev_length a
    unfold D1Logic.eventBound pairBudget at h
    simp only [D1Logic.decision,D1Logic.post,TreeStack.size_pair,unaryWord_length]
    omega
  | _ =>
    simp only [D1Logic.decision,D1Logic.deny,D1Logic.mark,TreeStack.size_pair,unaryWord_length]
    omega

variable {f cache}

theorem code_length (ok : Shadow tr f cache) {i : ℕ} (le : i ≤ Q) {d : Word}
    (hd : d.length ≤ 10*M+Q+32) : (code tr cache i d).length ≤ budget f M Q :=
  pairBudget_le (by rw [unaryWord_length]; exact le : (unaryWord i).length ≤ Q)
    (pairBudget_le (D1Logic.sized_base tr i le).1.bound
      (pairBudget_le (Flat.sized_base tr i le).bound (pairBudget_le hd (ok.room i le))))

theorem start_eq (ok : Shadow tr f cache) (zero : tr.anchor.val = 0) :
    start f M Q = code tr cache 0 [] := by
  have start' := D1Logic.start_value Q tr.anchor
  rw [zero] at start'
  rw [start,code,Trace.base,tr.start,start',ok.first]
  rfl

theorem advance_eq (ok : Shadow tr f cache) (q : Fin Q) {r : Request (Fin (M+1))}
    (cmd : tr.cmd q = .inr r) (before : Word) :
    advance f M Q (code tr cache q.val before) (requestCode r) =
      code tr cache (q.val+1) (result tr q) := by
  have bound := (D1Logic.sized_idx tr q).2
  have d := D1Logic.resolve_value (s := tr.idx q) bound.le (tr.cmd q)
  have new := D1Logic.tick_value (s := tr.idx q) (tr.certified q).valid bound q (tr.cmd q)
  have db := Flat.advance_value tr q (tr.idx q).state.owner
  have front := ok.step q r cmd
  rw [cmd] at d new db front
  change D1Logic.resolve Q _ false (requestCode r) = _ at d
  change D1Logic.tick M Q _ false (requestCode r) _ = _ at new
  have after : (tr.idx q).next q (.inr r) = tr.base (q.val+1) := by
    rw [tr.ending,Trace.after,cmd]
  rw [after] at new
  simp only [advance,code,save,ledger,Core.db,counter,Inspect.qTag,site,left_pair,right_pair,
    unaryWord_length,← tr.old q,result,cmd,d,new,D1Logic.core_encode,db]
  unfold recorded at front
  rw [front]

variable {send : Args → Word} (run : Trace (t z+1) (m z+1) α β γ A)

theorem boot (send : Args → Word) (ok : Shadow run f cache)
    (zero : run.anchor.val = 0) (seed : Word) :
    (channel f m t send).feed.start (z,seed) =
      (Channel.memo z seed (code run cache 0 []),[]) := by
  have room := code_length run ok (Nat.zero_le _) (d := []) (Nat.zero_le _)
  have init : (channel f m t send).initial z = code run cache 0 [] := start_eq run ok zero
  rw [Channel.start_eq _ (by rw [init]; exact room),init]

theorem tick (send : Args → Word) (ok : Shadow run f cache)
    (q : Fin (t z+1)) {r : Request (Fin (m z+1))}
    (cmd : run.cmd q = .inr r) (seed before reply : Word) :
    let prev := Channel.memo z seed (code run cache q.val before)
    let next := Channel.memo z seed (code run cache (q.val+1) (result run q))
    (channel f m t send).feed.tick (prev,requestCode r,reply) =
      (next,send (prev,next,reply)) := by
  have hd : (result run q).length ≤ 10*m z + (t z+1) + 32 := by
    rw [result,cmd]
    exact decision_length (D1Logic.sized_idx run q).2.le r
  have room := code_length run ok q.isLt hd
  apply Channel.tick_eq (channel f m t send) _ room
  simp only [channel,Channel.memo,page,Inspect.qTag,left_pair,right_pair,TreeStack.size_unary]
  exact advance_eq run ok q cmd before

end Core

end BeeKEMVariants.Dynamic.Feedback
