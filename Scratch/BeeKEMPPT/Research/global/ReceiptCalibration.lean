import Proofs.BeeKEM.Security.LivePublicProjection
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

namespace Proofs.BeeKEM.Security.Live.ReceiptCalibration

open IdealSecret

theorem tag_read {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
    (D : Data U Ω P n) (w : Ω) (p : Public.Root U P)
    (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (parse : Function.LeftInverse decode D.encode)
    (tag : P.PK) (secret : P.SK) (correct : (D.keys w).sk tag = secret) :
    enc (P.share tag (decode (D.rootOutput w p))) =
    enc (P.share ((D.publicInputs w).patch p.author p.op p.tree).top secret) := by
  rw [Data.rootOutput, parse, ← correct]
  simp only [Data.publicInputs, Tree.plan_top]
  exact congrArg enc ((D.keys w).symmetry _ _)

variable {I V : Type} [DecidableEq I]

def fill (p : List I) (j : Nat) (v z : I → V) (i : I) : V :=
  if i ∈ p.take j then v i else z i

variable (p : List I) (v z : I → V) (f : (I → V) → ℝ)

theorem fill_complete {n : Nat} (bound : p.length ≤ n)
    (uses : ∀ w, (∀ i ∈ p, w i = v i) → f w = f v) :
    f (fill p n v z) = f v := by
  apply uses
  intro i mem
  simp [fill, List.take_of_length_le bound, mem]

theorem local_step {j : Nat} {i : I}
    (found : (p.take (j + 1)) = p.take j ++ [i]) (fresh : i ∉ p.take j) :
    f (fill p (j + 1) v z) - f (fill p j v z) =
    f (Function.update (fill p j v z) i (v i)) -
      f (Function.update (fill p j v z) i (z i)) := by
  have step : fill p (j + 1) v z = Function.update (fill p j v z) i (v i) := by
    funext h
    by_cases eq : h = i
    · simp [eq, fill, found]
    simp [fill, found, eq]
  have now : Function.update (fill p j v z) i (z i) = fill p j v z := by
    funext h
    by_cases eq : h = i
    · simp [eq, fill, fresh]
    exact Function.update_of_ne eq _ _
  rw [step, now]

theorem sum_exact {n : Nat} (bound : p.length ≤ n)
    (uses : ∀ w, (∀ i ∈ p, w i = v i) → f w = f v) :
    f v = f z + ∑ j ∈ Finset.range n,
      (f (fill p (j+1) v z) - f (fill p j v z)) := by
  have zero : fill p 0 v z = z := by funext h; simp [fill]
  rw [Finset.sum_range_sub (fun j ↦ f (fill p j v z)), zero, fill_complete p v z f bound uses]
  ring

theorem contrast {n : Nat} (p' : List I) (g : (I → V) → ℝ)
    (bound : p.length ≤ n) (bound' : p'.length ≤ n)
    (uses : ∀ w, (∀ i ∈ p, w i = v i) → f w = f v)
    (uses' : ∀ w, (∀ i ∈ p', w i = v i) → g w = g v) :
    f v - g v = f z - g z + ∑ j ∈ Finset.range n,
      ((f (fill p (j+1) v z) - f (fill p j v z)) -
        (g (fill p' (j+1) v z) - g (fill p' j v z))) := by
  rw [Finset.sum_sub_distrib, sum_exact p v z f bound uses, sum_exact p' v z g bound' uses']
  ring

noncomputable def share (s t : Finset I) : ℝ :=
  if t ⊆ s then if s ⊆ t then 1 / 2 else 1 else 0

theorem split (s t : Finset I) (x y : ℝ) :
    share s t * (x - y) + share t s * (x - y) =
      if t ⊆ s ∨ s ⊆ t then x - y else 0 := by
  by_cases st : s ⊆ t <;> by_cases ts : t ⊆ s <;> simp [share, st, ts]
  ring

#print axioms tag_read
#print axioms local_step
#print axioms contrast
#print axioms split

end Proofs.BeeKEM.Security.Live.ReceiptCalibration
