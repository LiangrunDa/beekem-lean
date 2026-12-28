module

public import Proofs.BeeKEM.Security.SelectLevelsEndpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Phase.Private.Single

namespace Endpoint

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m) (k : Nat) (d : Target.Choice m q)
    (p : Ω → Transcript (User m) → Prop) (b : Bool)

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem cylinder {x : Ω} {y : Nat → Bits n}
    (hit : (x,y) ∈ actual D f B k p b) :
    let j := challengeCount ((D.derived f).game.run (B x) k (fun _ ↦ b) (x,y)).log
    μ.real {x} * (1 / 2^n)^j ≤ (law μ (uniform n)).real (actual D f B k p b) := by
  intro j
  have eq := joint_real μ {x} (Finset.range j) y
  rw [Finset.card_range] at eq
  rw [← eq]
  refine measureReal_mono ?_
  rintro ⟨a,t⟩ ⟨same,pre⟩
  change a = x at same
  subst a
  have agree := (D.derived f).run_prefix (B x) k (fun _ ↦ b) (x := (x,y)) (y := (x,t))
    ⟨rfl,fun i hi ↦ (pre i (Finset.mem_range.mpr hi)).symm⟩
  simp only [actual,Set.mem_ofPred_eq,agree.1] at hit ⊢
  exact hit

variable [Countable Ω] [MeasurableSingletonClass Ω]
    (before : ∀ x, Target.Before d (B x)) (limit : ∀ x, Game.QueryBound (B x) (q+1))

include before limit

theorem null_iff :
    law μ (uniform n) (switched D f B k d p b) = 0 ↔
      ∀ᵐ x ∂μ, ∀ y, (x,y) ∉ actual D f B k p b := by
  rw [← law_eq D f B k d p b before limit μ]
  constructor
  · intro zero
    rw [ae_iff_of_countable]
    intro x pos y hit
    have positive : 0 < μ.real {x} := ENNReal.toReal_pos pos (measure_ne_top μ _)
    have le := cylinder D f B k p b μ hit
    rw [← measureReal_eq_zero_iff] at zero
    rw [zero] at le
    exact (not_lt_of_ge le) (by positivity)
  intro all
  have fst : MeasurePreserving Prod.fst (law μ (uniform n)) μ := measurePreserving_fst
  exact measure_eq_zero_iff_ae_notMem.mpr
    ((fst.quasiMeasurePreserving.ae all).mono fun ω check ↦ check ω.2)

theorem union_null_iff :
    law μ (uniform n) (switched D f B k d p true ∪ switched D f B k d p false) = 0 ↔
      ∀ᵐ x ∂μ, ∀ y, (x,y) ∉ actual D f B k p false := by
  rw [measure_union_null_iff,null_iff D f B k d p true μ before limit,
    null_iff D f B k d p false μ before limit]
  refine ⟨And.right, fun ok ↦ ⟨ok.mono fun x safe y hit ↦ ?_,ok⟩⟩
  obtain ⟨t,eq⟩ := Residual.realized D f B k x y (fun _ ↦ true)
  apply safe t
  change p x (Public.visible ((D.derived f).game.run (B x) k (fun _ ↦ true) (x,y))) at hit
  rw [eq] at hit
  exact hit

end Endpoint

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
