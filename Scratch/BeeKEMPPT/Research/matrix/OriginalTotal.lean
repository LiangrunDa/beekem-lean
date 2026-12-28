import Scratch.BeeKEMPPT.Research.matrix.OriginalPlay

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide Live.Wide.Select MeasureTheory SingleChallenge Batch.Path Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.AddressSampler (finite)
open scoped BigOperators

theorem transfer {X Y Ω : Type} [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} {f : X × Y → Ω} (law : MeasurePreserving f (finite _) μ)
    (E : Set Ω) (g : X → Y → Bool) (eq : ∀ a b, g a b = true ↔ f (a,b) ∈ E) :
    μ.real E = 𝔼 a, 𝔼 b, if g a b then (1 : ℝ) else 0 := by
  classical
  rw [← law.measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
    mass, uniform_product]
  refine expect_congr rfl fun a _ ↦ expect_congr rfl fun b _ ↦ ?_
  simp [Set.indicator, eq a b]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 560000

variable {P : ℕ → Suite} {bits : ℕ → ℕ}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (S : Setup P bits)

section
variable {m q h : ℕ} (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)

theorem arm (queries : ∀ a, Game.QueryBound (A a) (q+1)) (b : Bool) :
    (sideLaw (S.S z) (bits z) m q h).real (event S z hh A k i b) =
    𝔼 w, 𝔼 u, score S z hh A k i w (if b then challenge S z hh A k i w else u) := by
  let : Countable (P z).SK := (S.e z).injective.countable
  let : Countable (P z).DK := (S.key z).injective.countable
  let g := fun w u ↦ result S z hh A k i w (if b then challenge S z hh A k i w else u)
  exact transfer (side_law S z m q h) (event S z hh A k i b) g
    (fun w u ↦ result_iff S z hh A k i queries w u b)

theorem amount (queries : ∀ a, Game.QueryBound (A a) (q+1)) :
    diff (Wide.Derived.rate hh (S.K z) (S.e z) (S.enc z) (S.decode z) (S.S z) A k) =
    ∑ j : Wide.Slot q, 𝔼 w, gain S z hh A k j w := by
  let : Countable (P z).SK := (S.e z).injective.countable
  let : Countable (P z).DK := (S.key z).injective.countable
  have main := sliced (board S z hh m q) (Wide.Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ A (Wide.Derived.tags x)) k (draws (S.S z) m q h) (fun _ ↦ queries _)
  refine main.trans (sum_congr rfl fun j _ ↦ ?_)
  change diff (fun b ↦ (sideLaw (S.S z) (bits z) m q h).real (event S z hh A k j b)) = _
  rw [diff, arm S z hh A k j queries, arm S z hh A k j queries, ← expect_sub_distrib]
  simp only [ite_true, Bool.false_eq_true, ite_false, Fintype.expect_const, gain, contrast]

end

variable {m q h r : ℕ → ℕ} {σ : ℕ → Type}
    (hh : ∀ z, 0 < h z) (T : Phase.Private.Tagged P bits m q σ r) (z k : ℕ)

def localActor (T : Phase.Private.Tagged P bits m q σ r) (z : ℕ) (a : Bits (r z)) :=
  Select.Meter.Actor.select (Phase.Private.read T z a).value

theorem total :
    Phase.Private.totalFlex hh S T z k =
    𝔼 a : Bits (r z), ∑ j : Wide.Slot (q z),
      𝔼 w, gain S z (hh z) (localActor T z a) k j w := by
  rw [Phase.Private.totalFlex, Phase.Randomize.avg, Lottery.Retry.mean]
  let v := fun i : Fin (Phase.Private.count r z) ↦
    Residual.flexTotal hh S.K S.e S.S (Phase.Private.flexPlayer T i.val) S.enc S.decode z k
  have mid : (∑ i, v i) / Phase.Private.count r z = 𝔼 i, v i := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  refine mid.trans ?_
  symm
  refine Fintype.expect_equiv (Lottery.AddressSampler.rank (r z)) _ _ fun a ↦ ?_
  unfold localActor
  rw [Phase.Private.read_value]
  exact (amount S z (hh z) _ k
    (Select.Meter.Actor.tagged_limit (Phase.Private.fix T _) z)).symm

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
