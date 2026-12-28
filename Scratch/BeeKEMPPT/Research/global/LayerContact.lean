import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Proofs.BeeKEM.LayerContact

variable {V : Type} {link : V → V → Prop} {live : V → Prop}
  {rank : V → ℕ} {x y : V} {r : ℕ}

inductive Trail (link : V → V → Prop) (live : V → Prop) : V → V → Prop
  | here (x : V) (ok : live x) : Trail link live x x
  | step {x y z : V} (ok : live x) (edge : link x y)
      (rest : Trail link live y z) : Trail link live x z

theorem cross (path : Trail link live x y)
    (drop : ∀ a b, link a b → rank a ≤ rank b + 1)
    (start : r ≤ rank x) (finish : rank y ≤ r) :
    ∃ a, live a ∧ rank a = r := by
  induction path with
  | here x ok => exact ⟨x,ok,le_antisymm finish start⟩
  | @step x u y ok e _ ih =>
    by_cases eq : rank x = r
    · exact ⟨x,ok,eq⟩
    · have bound := drop x u e
      exact ih (by omega) finish

theorem cut (path : Trail link live x y)
    (drop : ∀ a b, link a b → rank a ≤ rank b + 1)
    (start : r ≤ rank x) (finish : rank y ≤ r)
    (removed : ∀ a, rank a = r → ¬live a) : False := by
  obtain ⟨a,ha,eq⟩ := cross path drop start finish
  exact removed a eq ha

theorem contact_cross (path : Trail link live x y) (after : V → Prop)
    (first : after x) (last : ¬ after y)
    (drop : ∀ a b, link a b → after a → after b → rank a ≤ rank b + 1)
    (exit : ∀ a b, link a b → after a → ¬ after b → rank a = 1)
    (start : r ≤ rank x) (pos : 0 < r) :
    ∃ a, live a ∧ after a ∧ rank a = r := by
  induction path with
  | here x ok => exact (last first).elim
  | @step x u y ok e _ ih =>
    by_cases eq : rank x = r
    · exact ⟨x,ok,first,eq⟩
    by_cases next : after u
    · have bound := drop x u e first next
      exact ih next last (by omega)
    · have boundary := exit x u e first next
      omega

def mixed (f : Finset ℕ → ℝ) : List ℕ → Finset ℕ → ℝ
  | [], s => f s
  | i :: is, s => mixed f is s - mixed f is (insert i s)

variable {f g : Finset ℕ → ℝ} {i : ℕ}

theorem same (independent : ∀ s, f (insert i s) = f s) (l : List ℕ) (s : Finset ℕ) :
    mixed f l (insert i s) = mixed f l s := by
  induction l generalizing s with
  | nil => exact independent s
  | cons j l ih =>
    rw [mixed, mixed, ih s, Finset.insert_comm j i s, ih (insert j s)]

theorem missing (l : List ℕ) (member : i ∈ l)
    (independent : ∀ s, f (insert i s) = f s) (s : Finset ℕ) : mixed f l s = 0 := by
  induction l generalizing s with
  | nil => contradiction
  | cons j l ih =>
    rcases List.mem_cons.mp member with rfl | mem
    · rw [mixed, same independent, sub_self]
    · rw [mixed, ih mem, ih mem, sub_self]

theorem add (l : List ℕ) (s : Finset ℕ) :
    mixed (fun a ↦ f a + g a) l s = mixed f l s + mixed g l s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [mixed, mixed, mixed, ih s, ih (insert i s)]
    ring

variable {ε : ℝ}

theorem nonempty (l : List ℕ) (s : Finset ℕ) (h : s.Nonempty)
    (bound : ∀ a, a.Nonempty → |f a| ≤ ε) : |mixed f l s| ≤ 2 ^ l.length * ε := by
  induction l generalizing s with
  | nil => simpa [mixed] using bound s h
  | cons i l ih =>
    rw [mixed]
    have h1 := ih s h
    have h2 := ih (insert i s) ⟨i,Finset.mem_insert_self ..⟩
    have ht := abs_sub (mixed f l s) (mixed f l (insert i s))
    rw [List.length_cons, pow_succ]
    linarith

theorem project (l : List ℕ) (bound : ∀ a, a.Nonempty → |f a| ≤ ε) :
    |mixed f l ∅ - f ∅| ≤ (2 ^ l.length - 1) * ε := by
  induction l with
  | nil => simp [mixed]
  | cons i l ih =>
    rw [mixed, show mixed f l ∅ - mixed f l (insert i ∅) - f ∅ =
      mixed f l ∅ - f ∅ - mixed f l (insert i ∅) by ring]
    have h2 := nonempty l (insert i ∅) ⟨i,Finset.mem_insert_self ..⟩ bound
    have ht := abs_sub (mixed f l ∅ - f ∅) (mixed f l (insert i ∅))
    rw [List.length_cons, pow_succ]
    linarith

end Proofs.BeeKEM.LayerContact
