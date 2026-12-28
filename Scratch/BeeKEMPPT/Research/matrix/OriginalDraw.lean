import Proofs.BeeKEM.PPT.Frontier.TallyEndpoints
import Proofs.BeeKEM.Security.LivePublicReplay
import Scratch.BeeKEMPPT.ScalarMean

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

open IdealSecret Live Live.Wide Live.Wide.Select MeasureTheory Finset
open scoped BigOperators
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.AddressSampler (finite finite_prod)

theorem finite_pi (I X : Type) [Fintype I] [DecidableEq I] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] :
    finite (I → X) = Measure.pi fun _ : I ↦ finite X := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [Measure.pi_singleton]
  simp [finite, ENNReal.inv_pow]

theorem lift {X Y : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ] {f : X → Y}
    (I : Type) [Fintype I] [DecidableEq I] (hf : MeasurePreserving f (finite X) μ) :
    MeasurePreserving (fun x : I → X ↦ f ∘ x) (finite (I → X))
      (Measure.pi fun _ : I ↦ μ) := by
  rw [finite_pi]
  exact measurePreserving_pi (fun _ : I ↦ finite X) (fun _ ↦ μ) (f := fun _ ↦ f) (fun _ ↦ hf)

theorem both {A B X Y : Type} [Fintype A] [Fintype B] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {f : A → X} {g : B → Y} (hf : MeasurePreserving f (finite A) μ)
    (hg : MeasurePreserving g (finite B) ν) :
    MeasurePreserving (Prod.map f g) (finite (A × B)) (μ.prod ν) := by
  rw [← finite_prod]
  exact hf.prod hg

theorem mass {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] (E : Set X) :
    (finite X).real E = 𝔼 i, E.indicator (fun _ ↦ (1 : ℝ)) i := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Set.indicator, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    measureReal_def, finite]
  rw [Measure.uniformOfFinset_apply, card_univ, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

abbrev Extra (m q h b c : ℕ) := (Index m q h → Bits b) × (Index m q h → Bits c)
abbrev RowBits (m q h b l c : ℕ) := (Bits l × Bits l) × (Fin h → Extra m q h b c)
abbrev DrawBits (m q h b l c : ℕ) :=
  (Address m q h → Bits l) × (Wide.Slot q → RowBits m q h b l c)
abbrev Trials (m q h b l c : ℕ) := DrawBits m q h b l c × Position.Prefix (Bits b) (q+1)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z m q h : ℕ)

abbrev Toss (S : Setup P bits) (z m q h : ℕ) :=
  DrawBits m q h (bits z) (S.pairs z).length (S.coins z).length

abbrev Trial (S : Setup P bits) (z m q h : ℕ) :=
  Trials m q h (bits z) (S.pairs z).length (S.coins z).length

def pair (u : Bits (S.pairs z).length) := ((S.pairs z).run u).value
def coin (u : Bits (S.coins z).length) := ((S.coins z).run u).value

def sample (u : Toss S z m q h) : Draw (P z) m q h :=
  (pair S z ∘ u.1, fun i ↦
    let v := u.2 i
    (((pair S z v.1.1).1, pair S z v.1.2), fun j ↦
      ((S.key z).symm ∘ (v.2 j).1, coin S z ∘ (v.2 j).2)))

theorem valid (u : Toss S z m q h) : Wide.Valid (S.K z) (sample S z m q h u) :=
  ⟨fun _ ↦ S.pointwise z _, fun _ ↦ S.pointwise z _⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

theorem sample_law :
    MeasurePreserving (sample S z m q h) (finite (Toss S z m q h)) (draws (S.S z) m q h) := by
  have hp : MeasurePreserving (pair S z) (finite (Bits (S.pairs z).length)) (S.S z).pairs :=
    Setup.exact_distribution _
  have hk : MeasurePreserving (S.key z).symm (finite (Bits (bits z))) (S.S z).keys :=
    Setup.exact_distribution (S.keys z)
  have hc : MeasurePreserving (coin S z) (finite (Bits (S.coins z).length)) (S.S z).coins :=
    Setup.exact_distribution _
  have hpk : MeasurePreserving Prod.fst (S.S z).pairs ((S.S z).pairs.map Prod.fst) :=
    ⟨measurable_fst, rfl⟩
  have head : MeasurePreserving _ _ (S.S z).root := both (hpk.comp hp) hp
  have extra : MeasurePreserving _ _ (Batch.Pool.extras (P := P z) (S.S z).keys
      (S.S z).coins (Wide.count m q h)) := both (lift (Index m q h) hk) (lift (Index m q h) hc)
  have row : MeasurePreserving _ _ (rowLaw (S.S z) m q h) := both head (lift (Fin h) extra)
  have hx := both (lift (Address m q h) hp) (lift (Wide.Slot q) row)
  exact hx

theorem side_law :
    MeasurePreserving
      (fun a : Trial S z m q h × Bits (bits z) ↦ ((sample S z m q h a.1.1, a.1.2), a.2))
      (finite _) (sideLaw (S.S z) (bits z) m q h) := by
  have hp : MeasurePreserving id (finite (Position.Prefix (Bits (bits z)) (q+1)))
      (Position.block (uniform (bits z)) (q+1)) := by
    unfold Position.Prefix
    rw [finite_pi]
    exact MeasurePreserving.id _
  have hx := both (both (sample_law S z m q h) hp) (MeasurePreserving.id (finite (Bits (bits z))))
  exact hx

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
