module

public import Proofs.BeeKEM.PPT.Frontier.PathFamily
public import Proofs.BeeKEM.PPT.Frontier.PathBound

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Levels.Family
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open VisibleRoute
open Select.Meter (Actor)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped clipped_pos)
open HistoryClient

namespace Paths

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {T : Tagged P bits m q σ r}
    {D : Phase.Private.Original P bits m σ r} {z : Nat}

open scoped ENNReal

def TaggedActions (fill : ∀ z, (P z).SK) (T : Tagged P bits m q σ r)
    (z : Nat) (ε : ℝ) : Prop :=
  ∀ ids y, CloseActions (fill z)
    (fun i : Fin (Phase.Private.count r z) ↦ flexPlayer T i.val z ids y) ε

def PlainActions (fill : ∀ z, (P z).SK) (D : Phase.Private.Original P bits m σ r)
    (q : Nat → Nat) (z : Nat) (ε : ℝ) : Prop :=
  ∀ y, CloseActions (fill z)
    (fun i : Fin (Phase.Private.count r z) ↦ rawPlayer q D i.val z y) ε

def SmallBias (p : Nat → ℝ → Prop) : Prop :=
  ∃ ε : Nat → ℝ, Negligible (fun z ↦ ENNReal.ofReal (ε z)) ∧
    ∀ᶠ z in Filter.atTop, 0 ≤ ε z ∧ p z (ε z)

theorem small_sum {p : Nat → ℝ → Prop} {X : Residual.Amount}
    (pq : PolyBound q) (ok : SmallBias p)
    (est : ∀ z ε, 0 ≤ ε → p z ε → ∀ k, 1 ≤ k →
      |X z k| ≤ fee (q z+1) ε + fee (q z+1) ε) :
    UniformSmall (Residual.magnitude X) := by
  obtain ⟨ε,tiny,good⟩ := ok
  obtain ⟨N,good⟩ := Filter.eventually_atTop.mp good
  have one := tiny.mul_poly ((pq.add (PolyBound.const 1)).add (PolyBound.const 1))
  refine UniformSmall.iff_accuracy.mpr fun d ↦ ?_
  obtain ⟨n,large⟩ := (one.add one) d
  refine ⟨max N n,fun z hz k low ↦ ?_⟩
  obtain ⟨start,finish⟩ := max_le_iff.mp hz
  obtain ⟨ne,valid⟩ := good z start
  have le := ENNReal.ofReal_le_ofReal (est z _ ne valid k low)
  rw [ENNReal.ofReal_add (by unfold fee; positivity) (by unfold fee; positivity),fee,
    ENNReal.ofReal_mul (by positivity)] at le
  rw [Nat.cast_add,Nat.cast_one,ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_add (by positivity) zero_le_one,ENNReal.ofReal_natCast,ENNReal.ofReal_one] at le
  specialize large z finish
  simp only [Nat.cast_add,Nat.cast_one] at large
  exact (mul_le_mul_right le _).trans large

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem tagged_small (pq : PolyBound q) (ok : SmallBias (TaggedActions S.fill T)) :
    UniformSmall (Residual.magnitude (flexSteps S T)) := by
  refine small_sum pq ok fun z ε ne close k low ↦ ?_
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  rw [flex_sum,EndClient.flex_clip]
  exact tagged_bound (Varying.positive q z) (S.K z) (S.e z) (S.enc z) (S.decode z) (S.S z)
    (fun i : Fin (Phase.Private.count r z) ↦ flexPlayer T i.val z) (clipped_pos q z low) 0 ne
    (Phase.Private.positive r z) (fun i ↦ Actor.tagged_limit (Phase.Private.fix T i.val) z) close

theorem plain_small (pq : PolyBound q) (ok : SmallBias (PlainActions S.fill D q)) :
    UniformSmall (Residual.magnitude (rawSteps S D q)) := by
  refine small_sum pq ok fun z ε ne close k low ↦ ?_
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  rw [raw_sum,EndClient.raw_clip]
  exact original_bound (Varying.positive q z) (S.K z) (S.e z) (S.S z) (q z)
    (fun i : Fin (Phase.Private.count r z) ↦ rawPlayer q D i.val z) (clipped_pos q z low) 0 ne
    (Phase.Private.positive r z) (fun i ↦ Actor.originals_limit q (Phase.Private.fix D i.val) z) close

end Paths

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
