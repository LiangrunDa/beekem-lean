import Proofs.BeeKEM.PPT.Samplers
import Proofs.BeeKEM.Security.LivePair
import Proofs.BeeKEM.Security.LayerShape

set_option autoImplicit false

namespace BeeKEM.CrossApplication

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Security.PPT
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret

variable {I : Type}

structure Lineage (I : Type) where
  root : I
  birth : I → I → I → Prop

namespace Lineage

variable (g : Lineage I)

inductive Below : I → Prop where
  | start : Below g.root
  | left {x a b} : Below x → g.birth x a b → Below a
  | right {x a b} : Below x → g.birth x a b → Below b

def edge (a b : I) : Prop := ∃ x, g.Below x ∧ g.birth x a b

theorem inputs {a b : I} (h : g.edge a b) : g.Below a ∧ g.Below b := by
  obtain ⟨_, path, born⟩ := h
  exact ⟨.left path born, .right path born⟩

end Lineage

inductive Call (I : Type) where
  | materialize (a : I)
  | share (a b : I)

def blocked (g : Lineage I) : Call I → Prop
  | .materialize a => g.Below a
  | .share a b => g.Below a ∧ (a = b ∨ g.edge a b ∨ g.edge b a)

def localAt (l r a : I) : Prop := a ≠ l ∧ a ≠ r

theorem has_local {g : Lineage I} {l r a b : I} (born : g.edge l r)
    (ok : ¬ blocked g (.share a b)) : localAt l r a ∨ localAt l r b := by
  obtain ⟨hl, hr⟩ := g.inputs born
  by_cases al : a = l
  · subst a
    exact .inr ⟨fun eq => ok ⟨hl, .inl eq.symm⟩, fun eq => ok ⟨hl, .inr (.inl (eq.symm ▸ born))⟩⟩
  by_cases ar : a = r
  · subst a
    exact .inr ⟨fun eq => ok ⟨hr, .inr (.inr (eq.symm ▸ born))⟩, fun eq => ok ⟨hr, .inl eq.symm⟩⟩
  exact .inl ⟨al, ar⟩

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (W : Wire P) (C : Local)
    (z : ℕ) (seeds : I → Bits (S.pairs z).length)

def pub (a : I) : Word := W.pk z ((S.pairs z).run (seeds a)).value.1

def secret (a : I) : Word := message S z ((S.pairs z).run (seeds a)).value.2

def real : Call I → Word
  | .materialize a => secret S z seeds a
  | .share a b => C.share (z, pub S W z seeds b, secret S z seeds a)

theorem swap (good : ShareCorrect S W C) (a b : I) :
    C.share (z, pub S W z seeds b, secret S z seeds a) =
      C.share (z, pub S W z seeds a, secret S z seeds b) := by
  unfold pub secret
  rw [good, good, ← S.pointwise z (seeds a), ← S.pointwise z (seeds b),
    (S.K z).symmetry]

def ask (C : Local) (z : ℕ) (pk : I → Word) (cache : I → Option Word) : Call I → Option Word
  | .materialize a => cache a
  | .share a b =>
    match cache a with
    | some s => some (C.share (z, pk b, s))
    | none => (cache b).map (fun s => C.share (z, pk a, s))

variable [DecidableEq I]

def retained (l r a : I) : Option Word :=
  if a ≠ l ∧ a ≠ r then some (secret S z seeds a) else none

theorem answer (good : ShareCorrect S W C) {g : Lineage I} {l r : I} (born : g.edge l r)
    (q : Call I) (ok : ¬ blocked g q) :
    ask C z (pub S W z seeds) (retained S z seeds l r) q = some (real S W C z seeds q) := by
  cases q with
  | materialize a =>
    obtain ⟨hl, hr⟩ := g.inputs born
    have keep : a ≠ l ∧ a ≠ r :=
      ⟨fun eq => ok (eq.symm ▸ hl), fun eq => ok (eq.symm ▸ hr)⟩
    simp only [ask, retained, ite_eq_left keep, real]
  | share a b =>
    by_cases keep : a ≠ l ∧ a ≠ r
    · simp only [ask, retained, ite_eq_left keep, real]
    have other : b ≠ l ∧ b ≠ r := (has_local born ok).resolve_left keep
    simp only [ask, retained, ite_eq_right keep, ite_eq_left other, Option.map_some, real]
    exact congrArg some (swap S W C z seeds good b a)

inductive Program (I X : Type) where
  | done (x : X)
  | request (q : Call I) (next : Word → Program I X)

variable {X : Type}

def run (reply : Call I → Word) : Program I X → X
  | .done x => x
  | .request q next => run reply (next (reply q))

def seen (reply : Call I → Word) : Program I X → List (Call I)
  | .done _ => []
  | .request q next => q :: seen reply (next (reply q))

def replay (reply : Call I → Option Word) : Program I X → Option X
  | .done x => some x
  | .request q next => (reply q).bind fun y => replay reply (next y)

theorem replay_ok (good : ShareCorrect S W C) {g : Lineage I} {l r : I} (born : g.edge l r)
    (a : Program I X) (ok : ∀ q ∈ seen (real S W C z seeds) a, ¬ blocked g q) :
    replay (ask C z (pub S W z seeds) (retained S z seeds l r)) a =
      some (run (real S W C z seeds) a) := by
  induction a with
  | done => rfl
  | request q next ih =>
    rw [replay, answer S W C z seeds good born q (ok q (by simp [seen])), Option.bind_some, run]
    exact ih _ (fun k hk => ok k (List.mem_cons_of_mem _ hk))

theorem answer_sound (good : ShareCorrect S W C) {l r : I} (q : Call I) (w : Word)
    (h : ask C z (pub S W z seeds) (retained S z seeds l r) q = some w) :
    w = real S W C z seeds q := by
  cases q with
  | materialize a =>
    simp only [ask, retained, real] at *
    split at h
    · exact (Option.some.inj h).symm
    · cases h
  | share a b =>
    simp only [ask, retained, real] at *
    by_cases ha : a ≠ l ∧ a ≠ r
    · rw [ite_eq_left ha] at h
      exact (Option.some.inj h).symm
    rw [ite_eq_right ha] at h
    by_cases hb : b ≠ l ∧ b ≠ r
    · rw [ite_eq_left hb] at h
      exact (Option.some.inj h).symm.trans (swap S W C z seeds good b a)
    rw [ite_eq_right hb] at h
    cases h

theorem replay_sound (good : ShareCorrect S W C) {l r : I} (a : Program I X) (x : X)
    (h : replay (ask C z (pub S W z seeds) (retained S z seeds l r)) a = some x) :
    x = run (real S W C z seeds) a := by
  induction a with
  | done => exact (Option.some.inj h).symm
  | request q next ih =>
    rw [replay] at h
    cases ans : ask C z (pub S W z seeds) (retained S z seeds l r) q with
    | none => rw [ans] at h; cases h
    | some w =>
      rw [ans, Option.bind_some, answer_sound S W C z seeds good q w ans] at h
      exact ih _ h

theorem replay_gate (good : ShareCorrect S W C) (l r : I) (a : Program I X)
    (test : X → Bool)
    (support : test (run (real S W C z seeds) a) = true →
      ∃ g : Lineage I, g.edge l r ∧ ∀ q ∈ seen (real S W C z seeds) a, ¬ blocked g q) :
    ((replay (ask C z (pub S W z seeds) (retained S z seeds l r)) a).map test).getD false =
      test (run (real S W C z seeds) a) := by
  cases h : replay (ask C z (pub S W z seeds) (retained S z seeds l r)) a with
  | some x => rw [replay_sound S W C z seeds good a x h]; rfl
  | none =>
    cases score : test (run (real S W C z seeds) a) with
    | false => rfl
    | true =>
      obtain ⟨g, born, ok⟩ := support score
      rw [replay_ok S W C z seeds good born a ok] at h
      cases h

section
omit [DecidableEq I]

def scrub (stop : Call I → Bool) (fill : Call I → Word) : Program I X → Program I X
  | .done x => .done x
  | .request q next =>
    if stop q then scrub stop fill (next (fill q))
    else .request q (fun v => scrub stop fill (next v))

theorem scrub_clean (stop : Call I → Bool) (fill reply : Call I → Word)
    (a : Program I X) :
    ∀ q ∈ seen reply (scrub stop fill a), stop q = false := by
  induction a with
  | done => simp [scrub, seen]
  | request q next ih =>
    cases h : stop q with
    | true => simpa only [scrub, h, ite_true] using ih (fill q)
    | false =>
      simp only [scrub, h, Bool.false_eq_true, ite_false, seen, List.mem_cons]
      rintro k (rfl | hk)
      · exact h
      · exact ih _ k hk

theorem scrub_ok (stop : Call I → Bool) (fill reply : Call I → Word)
    (a : Program I X) (ok : ∀ q ∈ seen reply a, stop q = false) :
    run reply (scrub stop fill a) = run reply a := by
  induction a with
  | done => rfl
  | request q next ih =>
    have h := ok q (by simp [seen])
    simp only [scrub, h, Bool.false_eq_true, ite_false, run]
    exact ih _ (fun k hk => ok k (List.mem_cons_of_mem _ hk))

theorem scrub_split (stop : Call I → Bool) (fill reply : Call I → Word) (a : Program I X)
    (eligible : Bool) (score : X → ℝ) :
    score (run reply a) - (if eligible then score (run reply (scrub stop fill a)) else 0) =
      (if eligible then 0 else score (run reply a)) +
      (if eligible && (seen reply a).any stop then
        score (run reply a) - score (run reply (scrub stop fill a)) else 0) := by
  cases eligible with
  | false => simp
  | true =>
    cases hit : (seen reply a).any stop with
    | true => simp
    | false =>
      have ok : ∀ q ∈ seen reply a, stop q = false := by
        intro q hq
        cases eq : stop q with
        | false => rfl
        | true =>
          have yes : (seen reply a).any stop = true := List.any_eq_true.mpr ⟨q, hq, eq⟩
          exact Bool.noConfusion (hit.symm.trans yes)
      rw [scrub_ok _ _ _ _ ok]
      simp

end

theorem scrub_replay (good : ShareCorrect S W C) {g : Lineage I} {l r : I}
    (born : g.edge l r) (stop : Call I → Bool) (guard : ∀ q, blocked g q → stop q = true)
    (fill : Call I → Word) (a : Program I X) :
    replay (ask C z (pub S W z seeds) (retained S z seeds l r)) (scrub stop fill a) =
      some (run (real S W C z seeds) (scrub stop fill a)) := by
  apply replay_ok S W C z seeds good born
  intro q hq ban
  exact Bool.noConfusion ((guard q ban).symm.trans (scrub_clean _ _ _ _ q hq))

section Pair
open Live

theorem prior_safe (g : DAG) (k : ℕ) :
    BeePred g k (.compromise true ∅ :: Pair.log) := by
  intro u n c _ x s leak o mem
  simp [Pair.log] at leak
  have empty : s = ∅ := leak.2
  exact False.elim (by simpa [empty] using (ctou_seen mem).1)

variable {P₀ : Suite} (I₀ : Public.Inputs Bool P₀)

theorem prior_held (k : ℕ) (hk : 1 ≤ k) :
    I₀.retained none k true = [I₀.initial true] := by
  cases k with
  | zero => omega
  | succ n => simp [Public.Inputs.retained]

theorem first_peers (τ : Tape P₀) :
    layerPeers (Pair.tree I₀) false τ 0 = [I₀.initial true] ∧
    layerPeers (Pair.tree I₀) false τ 1 = [τ.dummy 2] := by
  rw [Pair.shape]
  exact ⟨rfl,rfl⟩

variable {b : ℕ} (judge : Pair.Response P₀ b → Pair.Judge P₀ b)

def early : Game.Player Bool (Pair.Response P₀ b) :=
  fun hello ↦ .ask (.compromise true) fun snap ↦ Pair.player (judge snap) hello

theorem early_bound : Game.QueryBound (early judge) 6 :=
  fun _ _ _ _ _ _ _ ↦ trivial

theorem early_step (k : ℕ) :
    I₀.plain k (none, ∅) (.compromise true) =
      ⟨(none, ∅), .inl (.snapshot (I₀.snapshot none k true)), 0, ∅, false⟩ := rfl

theorem early_program (k : ℕ) :
    I₀.tree (early judge) k =
      .ask (Pair.root I₀) 0 (fun v ↦ .stop
        { Pair.result I₀ (judge (.inl (.snapshot (I₀.snapshot none k true)))) v with
          log := .compromise true ∅ :: Pair.log }) := by
  simp only [Public.Inputs.tree, early, Pair.player, Public.Inputs.script, early_step,
    Pair.create_step, Pair.add_step, Pair.deliver_step, Pair.update_step,
    Pair.challenge_step, Public.reading]
  rfl

end Pair

end BeeKEM.CrossApplication

#print axioms BeeKEM.CrossApplication.Lineage.inputs
#print axioms BeeKEM.CrossApplication.has_local
#print axioms BeeKEM.CrossApplication.swap
#print axioms BeeKEM.CrossApplication.answer
#print axioms BeeKEM.CrossApplication.replay_ok
#print axioms BeeKEM.CrossApplication.answer_sound
#print axioms BeeKEM.CrossApplication.replay_sound
#print axioms BeeKEM.CrossApplication.replay_gate
#print axioms BeeKEM.CrossApplication.scrub_clean
#print axioms BeeKEM.CrossApplication.scrub_ok
#print axioms BeeKEM.CrossApplication.scrub_split
#print axioms BeeKEM.CrossApplication.scrub_replay
#print axioms BeeKEM.CrossApplication.prior_safe
#print axioms BeeKEM.CrossApplication.prior_held
#print axioms BeeKEM.CrossApplication.first_peers
#print axioms BeeKEM.CrossApplication.early_bound
#print axioms BeeKEM.CrossApplication.early_step
#print axioms BeeKEM.CrossApplication.early_program
