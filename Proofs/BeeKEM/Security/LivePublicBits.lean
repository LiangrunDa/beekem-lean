module

public import Proofs.BeeKEM.Security.LivePublicFan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public

open MeasureTheory IdealSecret
open scoped ENNReal

variable {U Ω T : Type} {P : Suite} {n j d : Nat}

theorem coordinate_mass (s : Finset (Fin n)) (z : Bits n) :
    (2 : ℝ≥0∞)^s.card * uniform n {w | ∀ i ∈ s, w i = z i} = 1 := by
  let put : ({i // i ∉ s} → Bool) ↪ Bits n :=
    ⟨fun x i ↦ if h : i ∈ s then z i else x ⟨i,h⟩, by
      intro x y eq
      funext i
      simpa only [dite_eq_right i.2] using congrFun eq i.val⟩
  have set : {w : Bits n | ∀ i ∈ s, w i = z i} = ↑(Finset.univ.map put) := by
    ext w
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro ok
      refine ⟨fun i ↦ w i.val, ?_⟩
      funext i
      change (if i ∈ s then z i else w i) = w i
      split
      · exact (ok i ‹_›).symm
      · rfl
    · rintro ⟨x,rfl⟩ i hi
      change (if h : i ∈ s then z i else x ⟨i,h⟩) = z i
      rw [dite_eq_left hi]
  have card : Fintype.card {i // i ∉ s} = n - s.card := by
    rw [Fintype.card_subtype_compl (fun i ↦ i ∈ s), Fintype.card_fin, Fintype.card_coe]
  have le : s.card ≤ n := by simpa only [Fintype.card_fin] using s.card_le_univ
  rw [set, ← sum_measure_singleton]
  simp only [uniform_singleton, Finset.sum_const, Finset.card_map, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le le,
    ENNReal.mul_div_cancel (by positivity) (by finiteness)]

def BitCost : Play U P n → Nat → Prop
  | .stop _, _ => True
  | .ask r next, d => ∀ y, ∃ b ≤ d,
      (∀ u c z, r = .challenge u c → y = .inr (some z) →
        ∃ s : Finset (Fin n), s.card + b ≤ d ∧
          ∀ w : Bits n, (∀ i ∈ s, w i = z i) →
            next (.inr (some w)) = next (.inr (some z))) ∧
      BitCost (next y) b

theorem BitCost.fan {a : Play U P n} (ok : BitCost a d) : Fan a (2^d) := by
  induction a generalizing d with
  | stop => exact Nat.one_le_pow _ _ (by decide)
  | ask r next ih =>
    intro y
    obtain ⟨b,le,obs,sub⟩ := ok y
    refine ⟨2^b, Nat.pow_le_pow_right (by decide) le, ?_, ih y sub⟩
    intro u c z hr hy
    obtain ⟨s,cost,eq⟩ := obs u c z hr hy
    refine ⟨2^s.card, ?_, ?_⟩
    · rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) cost
    · rw [Nat.cast_pow, Nat.cast_ofNat, ← coordinate_mass s z]
      exact mul_le_mul_right (measure_mono fun w h ↦ eq w h) _

def ReadsBits (A : Game.Player U (Controller.Reply n (Reply U P))) (d : Nat) : Prop :=
  ∀ y, BitCost (A y) d

theorem ReadsBits.branching {A : Game.Player U (Controller.Reply n (Reply U P))}
    (cost : ReadsBits A d) : Branching A (2^d) :=
  fun y ↦ (cost y).fan

end Proofs.BeeKEM.Security.Live.Public
