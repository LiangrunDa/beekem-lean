module

public import Proofs.BeeKEM.Security.ReadTreeWitness

@[expose] public section

namespace Proofs.BeeKEM.Security.ReadTree

open MeasureTheory FreshTape
open scoped ENNReal

variable {K T : Type} [MeasurableSpace K] (ν : Measure K)

def Fan : ReadTree K T → Nat → Prop
  | .stop _, d => 1 ≤ d
  | .reveal _ x go, d => Fan (go x) d
  | .ask _ _ _ go, d => ∀ z, ∃ a b : Nat, a*b ≤ d ∧
      1 ≤ a * ν {u | go u = go z} ∧ Fan (go z) b

variable {ν} {D : ReadTree K T} {d d' : Nat}

theorem Fan.mono (h : D.Fan ν d) (le : d ≤ d') : D.Fan ν d' := by
  induction D with
  | stop => exact le_trans h le
  | reveal _ z _ ih => exact ih z h
  | ask =>
    intro z
    obtain ⟨a,b,cost,large,sub⟩ := h z
    exact ⟨a,b,cost.trans le,large,sub⟩

theorem Fan.witness {Q : T → Prop} (h : D.Fan ν d) {p : Policy K} (hit : Q (D.eval p)) :
    Witness ν Q d D := by
  induction D generalizing d with
  | stop => exact .stop hit h
  | reveal _ z _ ih => exact .reveal (ih z h hit)
  | ask e j v go ih =>
    let z := p e j v
    obtain ⟨a,b,cost,large,sub⟩ := h z
    refine .ask {u | go u = go z} large cost ?_
    intro u eq
    rw [show go u = go z from eq]
    exact ih z sub hit

theorem Fan.probability [Countable K] [MeasurableSingletonClass K] [IsProbabilityMeasure ν]
    {Q : T → Prop} {f : Nat → Nat → Nat} {free : Nat → Prop}
    (h : D.Fan ν d) (fresh : D.Fresh f free) {p : Policy K} (hit : Q (D.eval p)) :
    1 ≤ d * series ν {t | Q (D.eval (indexed f t))} :=
  (h.witness hit).tape ν fresh

end Proofs.BeeKEM.Security.ReadTree
