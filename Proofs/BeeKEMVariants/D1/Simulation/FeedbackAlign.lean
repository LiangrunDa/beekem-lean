module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackCertified

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

namespace Clock

noncomputable section
open Stage Birth Play
open Live.Wide.Select.Meter (Actor)

variable {α β γ : Type}

def Align (f g : Point Q M → γ) : Diagram Q M γ → Prop
  | .leaf _ => True
  | .ask a next => f a = g a ∧ Align f g (next (g a))

variable {t : Diagram Q M γ} {f g : Point Q M → γ} {seen : Set (Addr Q M)}

theorem fill (fresh : t.Fresh Prod.fst seen) (f : Point Q M → γ) (base : Addr Q M → γ) :
    ∃ a : Addr Q M → γ, Align f (a ∘ Prod.fst) t ∧ ∀ i ∈ seen, a i = base i := by
  induction t generalizing base seen with
  | leaf => exact ⟨base,trivial,fun _ _ ↦ rfl⟩
  | ask a next ih =>
    obtain ⟨v,yes,kept⟩ := ih (f a) (fresh.2 (f a)) (Function.update base a.1 (f a))
    have point : v a.1 = f a := (kept _ (Set.mem_insert _ _)).trans (Function.update_self ..)
    refine ⟨v,?_,?_⟩
    · simp only [Align,Function.comp_apply,point,true_and]
      exact yes
    intro j mem
    have ne : j ≠ a.1 := fun eq ↦ fresh.1 (eq ▸ mem)
    rw [kept _ (Set.mem_insert_of_mem _ mem),Function.update_of_ne ne]

theorem run (h : Align f g t) : t.run f = t.run g := by
  induction t with
  | leaf => rfl
  | ask a next ih =>
    rw [Align] at h
    rw [Preload.Tree.run,Preload.Tree.run,h.1]
    exact ih _ h.2

theorem saved (req : Request (Fin M)) (a : Report Q M α β γ) (t : Diagram Q M γ) :
    Align f g (Play.save req a t) ↔ Align f g t := by
  induction t with
  | leaf => exact Iff.rfl
  | ask i next ih => simp only [Play.save,Align,ih]

theorem follows (i : Option (Point Q M)) (next : Option γ → Diagram Q M γ)
    (h : Align f g (prompt i next)) :
    i.map f = i.map g ∧ Align f g (next (i.map g)) := by
  cases i with
  | none => exact ⟨rfl,h⟩
  | some a =>
    rw [prompt,Align] at h
    exact ⟨congrArg some h.1,h.2⟩

variable (tr : Stage.Trace Q M α β γ A) (bad : Stage.Public Q M α γ → Bool)
  (w : ℕ → Bool) (clock : Fin Q → γ)

def remaining (n k : ℕ) :=
  diagram (instanceOf tr bad) (view tr n)
    ((D1Port.asActor tr.client).compile k (state tr n))

def lock (n k : ℕ) :=
  Align (supply (instanceOf tr bad) w clock) (offer tr) (remaining tr bad n k)

def finish (q : Fin Q) (req : Request (Fin M)) :=
  Play.call (instanceOf tr bad) clock (view tr q.val) req
    (challengeBit req (w (challengeCount (view tr q.val).idx.state.log)))

theorem advance {q : Fin Q} {req : Request (Fin M)} (cmd : tr.cmd q = .inr req)
    {k : ℕ} (eq : lock tr bad w clock q.val (k+1))
    (time : (view tr q.val).idx.state.log.length = q.val) :
    finish tr bad w clock q req = current tr bad q req ∧ lock tr bad w clock (q.val+1) k := by
  have enough := time.trans_lt q.isLt
  have idx : (⟨_,enough⟩ : Fin Q) = q := Fin.ext time
  have move := (old_move tr q).trans cmd
  rw [lock,remaining,Actor.compile] at eq
  rw [show ((D1Port.asActor tr.client).move (state tr q.val)).value = .inr req from move] at eq
  dsimp only at eq
  rw [diagram] at eq
  simp only [dite_eq_left enough,idx] at eq
  obtain ⟨hit,after⟩ := follows _ _ eq
  constructor
  · rw [finish,← respond_supply _ time,hit]
    rfl
  have rest := (saved _ _ _).mp after
  change Align _ _ (diagram (instanceOf tr bad) (current tr bad q req).state
    ((D1Port.asActor tr.client).compile k
      (tr.client.react (state tr q.val) (current tr bad q req).reply))) at rest
  rw [current_next tr bad cmd,← Play.resume tr bad cmd] at rest
  exact rest

theorem prefix_lock (h : lock tr bad w clock 0 Q) (n : ℕ) (le : n ≤ Q)
    (calls : ∀ i : Fin Q, i.val < n → ∃ r, tr.cmd i = .inr r) :
    lock tr bad w clock n (Q-n) ∧ (view tr n).idx.state.log.length = n := by
  induction n with
  | zero =>
    rw [Nat.sub_zero,view,tr.start]
    exact ⟨h,rfl⟩
  | succ n ih =>
    let j : Fin Q := ⟨n,le⟩
    obtain ⟨r,cmd⟩ := calls j (Nat.lt_succ_self _)
    obtain ⟨eq,time⟩ := ih (by omega) (fun i hi ↦ calls i (by omega))
    rw [show Q-n = Q-(n+1)+1 by omega] at eq
    refine ⟨(advance tr bad w clock cmd eq time).2,?_⟩
    change (view tr (j.val+1)).idx.state.log.length = _
    rw [Play.asked tr bad cmd,List.length_append]
    exact congrArg (·+1) time

def Sync := ∀ (q : Fin Q) (req : Request (Fin M)), tr.cmd q = .inr req →
  finish tr bad w clock q req = current tr bad q req

theorem sync (h : Align (supply (instanceOf tr bad) w clock) (offer tr)
    (root (instanceOf tr bad) tr.anchor (player tr.client Q))) : Sync tr bad w clock := by
  have start : lock tr bad w clock 0 Q := by
    rw [lock,remaining,view,state,tr.start]
    exact h
  intro q req cmd
  obtain ⟨eq,time⟩ := prefix_lock tr bad w clock start q.val q.isLt.le
    (fun j h ↦ all_before tr cmd j h.le)
  rw [show Q-q.val = Q-(q.val+1)+1 by omega] at eq
  exact (advance tr bad w clock cmd eq time).1

end
end Clock

end BeeKEMVariants.Dynamic.Feedback
