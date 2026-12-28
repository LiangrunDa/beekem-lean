module

public import Proofs.BeeKEM.Security.ResidualClose
public import Proofs.BeeKEM.Security.ScreenTape

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Residual

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m) (k : Nat)

theorem realized (x : Ω) (y : Nat → Bits n) (w : Nat → Bool) :
    ∃ t, Public.visible ((D.derived f).game.run (B x) k w (x,y)) =
      Public.visible ((D.derived f).game.run (B x) k (fun _ ↦ false) (x,t)) := by
  let out := fun p ↦ f x p.op (D.rootOutput x p)
  obtain ⟨t,h⟩ := Screen.realize (Controller.schedule w y)
    ((D.publicInputs x).tree_fresh out k (B x))
  refine ⟨t, ?_⟩
  rw [D.derived_tree, D.derived_tree]
  exact h

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ok : Rule m)

theorem cylinder {x : Ω} {y : Nat → Bits n} {b : Bool}
    (hit : (x,y) ∈ event ok D f B k b) :
    let j := challengeCount ((D.derived f).game.run (B x) k (fun _ ↦ b) (x,y)).log
    μ.real {x} * (1 / 2^n)^j ≤ rate ok D f B k μ b := by
  intro j
  have h := joint_real μ {x} (Finset.range j) y
  rw [Finset.card_range] at h
  rw [← h, rate]
  refine measureReal_mono ?_
  rintro ⟨v,z⟩ ⟨eq,pre⟩
  change v = x at eq
  subst v
  have same := (D.derived f).run_prefix (B x) k (fun _ ↦ b) (x := (x,y)) (y := (x,z))
    ⟨rfl,fun i hi ↦ (pre i (Finset.mem_range.mpr hi)).symm⟩
  simp only [event, Set.mem_ofPred_eq, same.1] at hit ⊢
  exact hit

theorem rate_of_absent {b : Bool}
    (none : ∀ᵐ x ∂μ, ∀ y, (x,y) ∉ event ok D f B k b) :
    rate ok D f B k μ b = 0 := by
  have fst : MeasurePreserving Prod.fst (law μ (uniform n)) μ := measurePreserving_fst
  rw [rate, measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
  exact (fst.quasiMeasurePreserving.ae none).mono fun ω h ↦ h ω.2

variable [Countable Ω]

theorem rate_zero_iff (b : Bool) :
    rate ok D f B k μ b = 0 ↔ ∀ᵐ x ∂μ, ∀ y, (x,y) ∉ event ok D f B k b := by
  refine ⟨?_, rate_of_absent D f B k μ ok⟩
  intro eq
  rw [ae_iff_of_countable]
  intro x pos y hit
  have positive : 0 < μ.real {x} := ENNReal.toReal_pos pos (measure_ne_top μ _)
  have le := cylinder D f B k μ ok hit
  rw [eq] at le
  exact (not_lt_of_ge le) (by positivity)

theorem ideal_zero_iff :
    rate ok D f B k μ false = 0 ↔ ∀ᵐ x ∂μ, ∀ w y,
      let t := Public.visible ((D.derived f).game.run (B x) k w (x,y))
      Game.Accept k true t → ok t = true := by
  rw [rate_zero_iff]
  refine Filter.eventually_congr <| Filter.Eventually.of_forall fun x ↦ ?_
  constructor
  · intro no w y t score
    obtain ⟨a,h⟩ := realized D f B k x y w
    have eq : t = _ := h
    by_cases bad : ok t = false
    · apply False.elim
      apply no a
      change outside ok k (Public.visible ((D.derived f).game.run (B x) k (fun _ ↦ false) (x,a)))
      rw [← eq]
      exact ⟨score,bad⟩
    · exact Bool.eq_true_of_not_eq_false bad
  · intro all y hit
    exact Bool.false_ne_true (hit.2.symm.trans (all (fun _ ↦ false) y hit.1))

theorem both_zero (h : rate ok D f B k μ false = 0) (b : Bool) :
    rate ok D f B k μ b = 0 := by
  apply rate_of_absent
  exact ((ideal_zero_iff D f B k μ ok).mp h).mono fun _ hx y hit ↦
    Bool.false_ne_true (hit.2.symm.trans (hx (fun _ ↦ b) y hit.1))

theorem diff_zero (h : rate ok D f B k μ false = 0) :
    diff (rate ok D f B k μ) = 0 := by
  rw [diff, both_zero D f B k μ ok h true, h, sub_self]

end Proofs.BeeKEM.Security.Live.Wide.Select.Residual
