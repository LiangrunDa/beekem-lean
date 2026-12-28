import Mathlib.Data.List.Pairwise
import Mathlib.Data.Set.Basic

namespace BeeKEM.Research.Conflict

variable {α : Type} [DecidableEq α] {old : Set α}

abbrev Marks (α : Type) := α → Option Bool

def permits (s : Marks α) (a : α) (b : Bool) : Prop :=
  s a = none ∨ s a = some b

def visit (s : Marks α) : List (α × Bool) → Bool × Marks α
  | [] => (true, s)
  | (a, b) :: xs =>
      if s a = none ∨ s a = some b then
        visit (Function.update s a (some b)) xs
      else (false, s)

theorem origin (s : Marks α) (xs : List (α × Bool)) {a : α} {b : Bool}
    (h : (visit s xs).2 a = some b) : s a = some b ∨ (a, b) ∈ xs := by
  induction xs generalizing s with
  | nil => exact Or.inl h
  | cons e xs ih =>
    obtain ⟨k, v⟩ := e
    simp only [visit] at h
    split at h
    · rcases ih _ h with h' | h'
      · by_cases ha : a = k
        · subst a
          rw [Function.update_self] at h'
          cases h'
          exact Or.inr (.head _)
        · rw [Function.update_of_ne ha] at h'
          exact Or.inl h'
      · exact Or.inr (.tail _ h')
    · exact Or.inl h

theorem all_pass (s : Marks α) (xs : List (α × Bool))
    (agree : ∀ k b, (k, b) ∈ xs → permits s k b)
    (unique : ∀ k b d, (k, b) ∈ xs → (k, d) ∈ xs → b = d) :
    (visit s xs).1 = true := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨k,v⟩ := e
    have h : s k = none ∨ s k = some v := agree k v (.head _)
    rw [visit, ite_eq_left h]
    apply ih
    · intro a b hb
      by_cases ha : a = k
      · subst a
        exact Or.inr (by
          rw [Function.update_self, unique k v b (.head _) (.tail _ hb)])
      · unfold permits
        rw [Function.update_of_ne ha]
        exact agree a b (.tail _ hb)
    · exact fun a b d hb hd ↦ unique a b d (.tail _ hb) (.tail _ hd)

structure Trial (old : Set α) where
  events : List (α × Bool)
  hit : Bool
  clean : hit = true → ∀ k b d, (k, b) ∈ events → (k, d) ∈ events → b = d
  keep : hit = true → ∀ k ∈ old, (k, true) ∈ events

def Trial.clash (p q : Trial old) : Prop :=
  q.hit = true ∧ ∃ k ∉ old, ∃ b d, (k, b) ∈ p.events ∧ (k, d) ∈ q.events ∧ b ≠ d

inductive Tree (old : Set α) where
  | done (answer : Bool)
  | ask (p : Trial old) (next : Bool → Tree old)

def Tree.raw : Tree old → Bool
  | .done b => b
  | .ask p next => (next p.hit).raw

def Tree.path : Tree old → List (Trial old)
  | .done _ => []
  | .ask p next => p :: (next p.hit).path

def Tree.filtered : Tree old → Marks α → Bool
  | .done b, _ => b
  | .ask p next, s =>
      let v := visit s p.events
      (next (p.hit && v.1)).filtered v.2

def stable (old : Set α) (s : Marks α) : Prop := ∀ k ∈ old, s k = some true

theorem stable.visit {s : Marks α} (hs : stable old s) (xs : List (α × Bool)) :
    stable old (BeeKEM.Research.Conflict.visit s xs).2 := by
  induction xs generalizing s with
  | nil => exact hs
  | cons e xs ih =>
    obtain ⟨a,b⟩ := e
    rw [BeeKEM.Research.Conflict.visit]
    split
    · rename_i ok
      apply ih
      intro k hk
      by_cases h : k = a
      · subst a
        rw [Function.update_self]
        rw [hs k hk] at ok
        exact (ok.resolve_left (by simp)).symm
      · rw [Function.update_of_ne h]
        exact hs k hk
    · exact hs

theorem guarded_eq (T : Tree old) (s : Marks α) (hs : stable old s)
    (hp : T.path.Pairwise fun p q ↦ ¬ p.clash q)
    (ok : ∀ q ∈ T.path, q.hit = true → ∀ k b, (k,b) ∈ q.events → permits s k b) :
    T.filtered s = T.raw := by
  induction T generalizing s with
  | done _ => rfl
  | ask p next ih =>
    rw [Tree.path, List.pairwise_cons] at hp
    rw [Tree.path] at ok
    have bit : (p.hit && (visit s p.events).1) = p.hit := by
      cases h : p.hit with
      | false => rfl
      | true => simp [all_pass s _ (ok p (.head _) h) (p.clean h)]
    rw [Tree.filtered, Tree.raw]
    dsimp only
    rw [bit]
    apply ih p.hit _ (hs.visit _) hp.2
    intro q hq hit k b hb
    cases hm : (visit s p.events).2 k with
    | none => exact Or.inl hm
    | some d =>
      rcases origin s p.events hm with h | h
      · rcases ok q (.tail _ hq) hit k b hb with h' | h'
        · rw [h] at h'
          contradiction
        · exact Or.inr (hm.trans (h.symm.trans h'))
      · by_cases he : d = b
        · exact Or.inr (he ▸ hm)
        have fresh : k ∉ old := by
          intro hk
          have hd : d = true := Option.some.inj (hm.symm.trans (hs.visit _ k hk))
          exact he (hd.trans (q.clean hit k true b (q.keep hit k hk) hb))
        exact False.elim (hp.1 q hq ⟨hit, k, fresh, d, b, h, hb, he⟩)

variable [DecidablePred (· ∈ old)]

def initial (old : Set α) [DecidablePred (· ∈ old)] : Marks α :=
  fun k ↦ if k ∈ old then some true else none

theorem changed (T : Tree old) (h : T.filtered (initial old) ≠ T.raw) :
    ∃ i j : Fin T.path.length, i < j ∧ (T.path.get i).clash (T.path.get j) := by
  by_contra hn
  apply h
  apply guarded_eq
  · exact fun k hk ↦ by simp [initial, hk]
  · exact List.pairwise_iff_get.mpr fun i j hij he ↦ hn ⟨i,j,hij,he⟩
  · intro q _ hit k b hb
    by_cases hk : k ∈ old
    · exact Or.inr (by simp [initial, hk, ← q.clean hit k true b (q.keep hit k hk) hb])
    · exact Or.inl (by simp [initial, hk])

#print axioms changed

end BeeKEM.Research.Conflict
