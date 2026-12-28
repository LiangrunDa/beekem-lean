import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

namespace BeeKEM.Retry.ReadAudit

inductive EvalTree (Q X : Type) where
  | stop : X → EvalTree Q X
  | ask : Q → (Bool → EvalTree Q X) → EvalTree Q X

variable {Q X Y S R : Type}

def run (r : Q → Bool) : EvalTree Q X → X
  | .stop x => x
  | .ask q next => run r (next (r q))

def replay (g : Q → Option Bool) : EvalTree Q X → Option X
  | .stop x => some x
  | .ask q next => (g q).bind fun b => replay g (next b)

def used (r : Q → Bool) : EvalTree Q X → List Q
  | .stop _ => []
  | .ask q next => q :: used r (next (r q))

def follow (t : EvalTree Q X) (f : X → EvalTree Q Y) : EvalTree Q Y :=
  match t with
  | .stop x => f x
  | .ask q next => .ask q fun b => follow (next b) f

theorem replay_follow (g : Q → Option Bool) (t : EvalTree Q X) (f : X → EvalTree Q Y) :
    replay g (follow t f) = (replay g t).bind (fun x => replay g (f x)) := by
  induction t with
  | stop => rfl
  | ask q next ih =>
    cases eq : g q <;> simp [follow, replay, eq, ih]

theorem run_follow (r : Q → Bool) (t : EvalTree Q X) (f : X → EvalTree Q Y) :
    run r (follow t f) = run r (f (run r t)) := by
  induction t with
  | stop => rfl
  | ask q next ih => exact ih (r q)

theorem used_follow (r : Q → Bool) (t : EvalTree Q X) (f : X → EvalTree Q Y) :
    used r (follow t f) = used r t ++ used r (f (run r t)) := by
  induction t with
  | stop => rfl
  | ask q next ih => exact congrArg (q :: ·) (ih (r q))

theorem replay_complete (r : Q → Bool) (g : Q → Option Bool) (t : EvalTree Q X)
    (ok : ∀ q ∈ used r t, g q = some (r q)) :
    replay g t = some (run r t) := by
  induction t with
  | stop => rfl
  | ask q next ih =>
    have atQ := ok q (by simp [used])
    rw [replay, atQ, Option.bind_some, run]
    exact ih (r q) (fun k hk => ok k (List.mem_cons_of_mem _ hk))

theorem replay_sound (r : Q → Bool) (g : Q → Option Bool) (t : EvalTree Q X)
    (ok : ∀ q ∈ used r t, ∀ b, g q = some b → b = r q) (x : X)
    (eq : replay g t = some x) : run r t = x := by
  induction t with
  | stop v => exact Option.some.inj eq
  | ask q next ih =>
    cases h : g q with
    | none => simp [replay, h] at eq
    | some b =>
      have e := ok q (by simp [used]) b h
      subst b
      rw [replay, h, Option.bind_some] at eq
      exact ih (r q) (fun k hk => ok k (List.mem_cons_of_mem _ hk)) eq

def retry (one : S → R → EvalTree Q (Option X)) (score : X → EvalTree Q Y)
    (ended : EvalTree Q Y) (s : S) : List R → EvalTree Q Y
  | [] => ended
  | seed :: rest =>
    follow (one s seed) (fun hit => hit.elim (retry one score ended s rest) score)

section Retry
variable (one : S → R → EvalTree Q (Option X)) (score : X → EvalTree Q Y)
    (ended : EvalTree Q Y) (s : S) (seed : R) (rest : List R)

theorem replay_retry (g : Q → Option Bool) :
    replay g (retry one score ended s (seed :: rest)) =
      match replay g (one s seed) with
      | none => none
      | some none => replay g (retry one score ended s rest)
      | some (some x) => replay g (score x) := by
  rw [retry, replay_follow]
  cases replay g (one s seed) with
  | none => rfl
  | some b => cases b <;> rfl

theorem retry_miss (r : Q → Bool) (miss : run r (one s seed) = none) :
    run r (retry one score ended s (seed :: rest)) =
      run r (retry one score ended s rest) := by
  rw [retry, run_follow, miss]
  rfl

theorem retry_hit (r : Q → Bool) (x : X) (hit : run r (one s seed) = some x) :
    run r (retry one score ended s (seed :: rest)) = run r (score x) := by
  rw [retry, run_follow, hit]
  rfl

theorem used_retry_prefix (r : Q → Bool) (misses : List R)
    (failed : ∀ a ∈ misses, run r (one s a) = none) :
    used r (retry one score ended s (misses ++ rest)) =
      misses.flatMap (fun a => used r (one s a)) ++ used r (retry one score ended s rest) := by
  induction misses with
  | nil => rfl
  | cons a tail ih =>
    rw [List.cons_append, retry, used_follow, failed a (by simp), Option.elim_none,
      ih (fun b hb => failed b (List.mem_cons_of_mem _ hb)), List.flatMap_cons, List.append_assoc]
end Retry

section Labels
variable {K U V : Type} [DecidableEq K] [DecidableEq U] [DecidableEq V]
    [Fintype K] [Fintype U] [Fintype V]

theorem unique_expansion (t : EvalTree Q (Bool × K)) (r : Q → Bool)
    (left : K → U) (right : K → V) (guess : K → U → V → Q → Option Bool)
    (agrees : ∀ k q, q ∈ used r t → ∀ b, guess k (left k) (right k) q = some b → b = r q)
    (covers : ∀ k, run r t = (true, k) → ∀ q ∈ used r t,
      guess k (left k) (right k) q = some (r q)) :
    (if (run r t).1 then 1 else 0 : ℕ) =
      ∑ w : K × U × V,
        if w.2.1 = left w.1 ∧ w.2.2 = right w.1 ∧
          replay (guess w.1 w.2.1 w.2.2) t = some (true, w.1) then 1 else 0 := by
  have good (k : K) (u : U) (v : V) :
      (u = left k ∧ v = right k ∧ replay (guess k u v) t = some (true, k)) ↔
        (run r t = (true, k) ∧ u = left k ∧ v = right k) := by
    constructor
    · rintro ⟨rfl, rfl, eq⟩
      exact ⟨replay_sound r _ t (agrees k) _ eq, rfl, rfl⟩
    · rintro ⟨eq, rfl, rfl⟩
      exact ⟨rfl, rfl, (replay_complete r _ t (covers k eq)).trans (congrArg some eq)⟩
  obtain ⟨b, k, eq⟩ : ∃ b k, run r t = (b, k) := ⟨_, _, rfl⟩
  rw [Finset.sum_eq_single (k, left k, right k)]
  · have ok := good k (left k) (right k)
    simp [eq] at ok
    simp [eq, ok]
  · rintro ⟨k', u, v⟩ _ ne
    simp only [good, eq]
    refine ite_eq_right ?_
    rintro ⟨h, hu, hv⟩
    have e : k = k' := (Prod.mk.inj h).2
    subst k'
    exact ne (by rw [hu, hv])
  · simp

end Labels

section Digest

variable [DecidableEq Q]

def digest (r : Q → Bool) : EvalTree Q X → (Q → Option Bool) → List Bool
  | .stop _, _ => []
  | .ask q next, seen =>
    match seen q with
    | some b => digest r (next b) seen
    | none => r q :: digest r (next (r q)) (Function.update seen q (some (r q)))

def decode : EvalTree Q X → (Q → Option Bool) → List Bool → Option X
  | .stop x, _, _ => some x
  | .ask q next, seen, bits =>
    match seen q with
    | some b => decode (next b) seen bits
    | none =>
      match bits with
      | [] => none
      | b :: rest => decode (next b) (Function.update seen q (some b)) rest

private theorem cache_ok (r : Q → Bool) (seen : Q → Option Bool)
    (ok : ∀ k b, seen k = some b → b = r k) (q : Q) :
    ∀ k b, Function.update seen q (some (r q)) k = some b → b = r k := by
  intro k b
  by_cases e : k = q
  · subst k
    simp [eq_comm]
  · rw [Function.update_of_ne e]
    exact ok k b

theorem decode_digest (r : Q → Bool) (t : EvalTree Q X) (seen : Q → Option Bool)
    (ok : ∀ k b, seen k = some b → b = r k) (pad : List Bool) :
    decode t seen (digest r t seen ++ pad) = some (run r t) := by
  induction t generalizing seen with
  | stop => rfl
  | ask q next ih =>
    cases e : seen q with
    | some b =>
      have h := ok q b e
      subst b
      simp only [digest, e, run]
      unfold decode
      rw [e]
      exact ih (r q) _ ok
    | none =>
      simp only [digest, decode, e, run, List.cons_append]
      exact ih (r q) _ (cache_ok r seen ok q)

theorem digest_length (r : Q → Bool) (t : EvalTree Q X) (seen : Q → Option Bool)
    (ok : ∀ k b, seen k = some b → b = r k) :
    (digest r t seen).length = ((used r t).toFinset.filter fun k => seen k = none).card := by
  induction t generalizing seen with
  | stop => simp [digest, used]
  | ask q next ih =>
    cases e : seen q with
    | some b =>
      have h := ok q b e
      subst b
      simp only [digest, e, used, List.toFinset_cons, ih _ _ ok]
      apply congrArg Finset.card
      ext k
      by_cases same : k = q
      · simp [same, e]
      · simp [same]
    | none =>
      simp only [digest, e, used, List.toFinset_cons, List.length_cons, ih _ _ (cache_ok r seen ok q)]
      let s := (used r (next (r q))).toFinset
      let rem := s.filter fun k => Function.update seen q (some (r q)) k = none
      have eq : (insert q s).filter (fun k => seen k = none) = insert q rem := by
        ext k
        by_cases same : k = q
        · simp [same, e]
        · simp [rem, same]
      rw [eq, Finset.card_insert_of_notMem (show q ∉ rem by simp [rem])]

theorem distinct_digest (r : Q → Bool) (t : EvalTree Q X) :
    (digest r t (fun _ => none)).length = (used r t).toFinset.card ∧
      ∀ pad, decode t (fun _ => none) (digest r t (fun _ => none) ++ pad) = some (run r t) := by
  constructor
  · simpa using digest_length r t (fun _ => none) (by simp)
  · exact decode_digest r t (fun _ => none) (by simp)

end Digest

end BeeKEM.Retry.ReadAudit

#print axioms BeeKEM.Retry.ReadAudit.replay_follow
#print axioms BeeKEM.Retry.ReadAudit.run_follow
#print axioms BeeKEM.Retry.ReadAudit.used_follow
#print axioms BeeKEM.Retry.ReadAudit.replay_complete
#print axioms BeeKEM.Retry.ReadAudit.replay_sound
#print axioms BeeKEM.Retry.ReadAudit.replay_retry
#print axioms BeeKEM.Retry.ReadAudit.retry_miss
#print axioms BeeKEM.Retry.ReadAudit.retry_hit
#print axioms BeeKEM.Retry.ReadAudit.used_retry_prefix
#print axioms BeeKEM.Retry.ReadAudit.unique_expansion
#print axioms BeeKEM.Retry.ReadAudit.decode_digest
#print axioms BeeKEM.Retry.ReadAudit.digest_length
#print axioms BeeKEM.Retry.ReadAudit.distinct_digest
