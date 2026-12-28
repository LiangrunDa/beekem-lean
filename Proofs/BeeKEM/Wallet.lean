module

public import Proofs.BeeKEM.Concurrency

@[expose] public section

namespace Proofs.BeeKEM

namespace Retention

variable {α β : Type}

def trim (r : Retention) (xs : List α) : List α :=
  match r with
  | .all => xs
  | .last k => xs.take k

def registerKey (r : Retention) (held : List α) (newKey : α) : List α :=
  r.trim (newKey :: held)

def accumulate (r : Retention) (stream : List α) : List α :=
  stream.foldl r.registerKey []

theorem register_trim (r : Retention) (xs : List α) (a : α) :
    r.registerKey (r.trim xs) a = r.trim (a :: xs) := by
  cases r with
  | all => rfl
  | last k =>
    cases k with
    | zero => rfl
    | succ k =>
      simp [registerKey, trim, List.take_take]

theorem accumulate_eq (r : Retention) (xs : List α) :
    r.accumulate xs = r.trim xs.reverse := by
  induction xs using List.reverseRecOn with
  | nil => cases r <;> simp [accumulate, trim]
  | append_singleton xs x ih =>
    rw [accumulate, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [accumulate] at ih
    rw [ih, register_trim]
    simp

theorem limited (k : Nat) (stream : List α) : ((last k).accumulate stream).length ≤ k := by
  rw [accumulate_eq, trim, List.length_take]
  exact min_le_left _ _

theorem filterMap_trim (f : α → Option β) (xs : List α)
    (h : ∀ x ∈ xs, (f x).isSome = true) (r : Retention) :
    (r.trim xs).filterMap f = r.trim (xs.filterMap f) := by
  cases r with
  | all => rfl
  | last k =>
    induction xs generalizing k with
    | nil => simp [trim]
    | cons x xs ih =>
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (by simp))
      have hs := ih (fun a ha ↦ h a (List.mem_cons_of_mem _ ha))
      cases k <;> simp_all [trim]

end Retention

namespace Network

variable {U : Type} [DecidableEq U] {P : Suite} (N : Network U P)

def personalStream (K : Keys P) (s : View) (x : U) : List (P.PK × P.SK) :=
  ((N.archive s x .all).map fun p ↦ (p, K.sk p)).reverse

theorem wallet_eq (K : Keys P) (s : View) (x : U) (r : Retention) :
    N.wallet K s x r = r.accumulate (N.personalStream K s x) := by
  let ids := (N.issued s x).sort (· ≥ ·)
  have h : ∀ j ∈ ids, (N.personal x j).isSome = true := by
    intro j hj
    exact (Finset.mem_filter.mp ((Finset.mem_sort _).mp hj)).2
  have he : r.keep (N.issued s x) = r.trim ids := by cases r <;> rfl
  rw [Retention.accumulate_eq, personalStream, List.reverse_reverse, wallet, archive, he,
    Retention.filterMap_trim _ _ h]
  change _ = r.trim ((ids.filterMap (N.personal x)).map fun p ↦ (p, K.sk p))
  cases r with
  | all => rfl
  | last k => simp [Retention.trim, List.map_take]

theorem wallet_length (K : Keys P) (s : View) (x : U) (k : Nat) :
    (N.wallet K s x (.last k)).length ≤ k := by
  rw [wallet_eq]
  exact Retention.limited k _

theorem streaming_cuc {K : Keys P} {ops : Nat → Action U P} {s : View}
    {i n k : Nat} {u x : U} {τ : Tape P}
    (hc : N.dag.Closed s) (hh : N.Honest K ops s) (ho : N.Ok K ops s)
    (hi : i ∈ s) (hu : ops i = .update u τ) (hx : (N.materialize (N.dag.past i)).Member x)
    (hb : N.Bound (N.dag.atEvent i) x n) (recent : ((N.issued s x).filter (n < ·)).card < k) :
    let localKeys := (N.personalStream K s x).foldl (Retention.last k).registerKey []
    localKeys.length ≤ k ∧
      N.recover s i x localKeys = some (K.sk (τ.key (N.materialize (N.dag.past i)).depth)) := by
  have h := window_cuc hc hh ho hi hu hx hb recent
  rw [wallet_eq] at h
  exact ⟨Retention.limited k _, h⟩

end Network
end Proofs.BeeKEM
