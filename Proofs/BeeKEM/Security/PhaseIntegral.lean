module

public import Proofs.BeeKEM.Security.PhasePartition
public import Proofs.BeeKEM.Security.PhaseTelescopeUniform
public import Proofs.BeeKEM.Security.PhaseTicket

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {U Ω : Type} {P : Suite} {n k lo hi : Nat}

open Wide.Select.Lottery.Retry (mean)
variable {Q N : Nat}

abbrev Seed (n N Q : Nat) := Fin (N * 2^(n*Q))

def width (bits q N L : Nat → Nat) (z : Nat) := (N z * 2^(bits z*(q z+1))) * L z

theorem Partition.nonempty (J : Partition Q N) (n : Nat) : 0 < N * 2^(n*Q) :=
  Nat.mul_pos J.positive (by positivity)

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n)
    (B : Ω → Player U P n) (k : Nat) (J : Partition Q N)
    [MeasurableSpace Ω]
    (μ : Measure Ω)

noncomputable def score (b : Bool) := (law μ (uniform n)).real (D.derivedEvent f B k b)

def segment (J : Partition Q N) (k : Nat) (i : Fin N)
    (r : Fin Q → Bits n) (A : Player U P n) : Player U P n :=
  player k (J.right i) (truncate ((J.ord i).trans (J.le i)) r) A

theorem integrate (i : Fin N) (b : Bool) :
    (∫ r, score D f (fun x ↦ segment J k i r (B x)) k μ b ∂block (uniform n) Q) =
      prefixRate μ n N J.ends (mixed D f B k) i b := by
  let F : (Fin (J.left i) → Bits n) → ℝ :=
    fun p ↦ score D f (fun x ↦ player k (J.right i) p (B x)) k μ b
  let trunc := truncate_preserving (uniform n) ((J.ord i).trans (J.le i))
  change (∫ r, F (truncate ((J.ord i).trans (J.le i)) r) ∂block (uniform n) Q) = _
  rw [← integral_map trunc.measurable.aemeasurable
    (measurable_of_countable F).aestronglyMeasurable, trunc.map_eq,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_eq_mul,mul_comm]
  simp only [F, score, transfer D f B k p b (J.ord i)]
  rfl

theorem diff_mean {T : Nat} (r : Fin T → Bool → ℝ) :
    Batch.Path.diff (fun b ↦ mean (fun i ↦ r i b)) = mean (fun i ↦ Batch.Path.diff (r i)) := by
  simp only [mean,Batch.Path.diff,Finset.sum_sub_distrib,sub_div]

def stage (J : Partition Q N) (k : Nat) (d : Seed n N Q) (A : Player U P n) : Player U P n :=
  segment J k (ticket n N Q d).1 (ticket n N Q d).2 A

theorem stage_limit {A : Player U P n} (d : Seed n N Q) (h : Game.QueryBound A Q) :
    Game.QueryBound (stage J k d A) Q :=
  limit _ _ _ h

variable [Countable Ω] [MeasurableSingletonClass Ω] [IsFiniteMeasure μ]

omit [Countable Ω] [MeasurableSingletonClass Ω] [IsFiniteMeasure μ] in
theorem mean_score (b : Bool) :
    mean (fun d ↦ score D f (fun x ↦ stage J k d (B x)) k μ b) =
      Wave.average (prefixRate μ n N J.ends (mixed D f B k)) b := by
  rw [show (fun d ↦ score D f (fun x ↦ stage J k d (B x)) k μ b) =
      (fun d ↦ score D f (fun x ↦ segment J k (ticket n N Q d).1 (ticket n N Q d).2
        (B x)) k μ b) from rfl,
    mean_ticket n N Q (fun i r ↦ score D f (fun x ↦ segment J k i r (B x)) k μ b)]
  simp only [integrate]
  rfl

theorem signed (lim : ∀ x, Game.QueryBound (B x) Q) :
    Batch.Path.diff (score D f B k μ) = (N : ℝ) *
      mean (fun d ↦ Batch.Path.diff (score D f (fun x ↦ stage J k d (B x)) k μ)) := by
  have eq := average_signed μ n N J.ends (mixed D f B k) (measurable_mixed D f B k)
  rw [J.start, J.finish, first, last D f B k Q (fun x ↦ (lim x).hybrid _ _)] at eq
  rw [← diff_mean (fun d ↦ score D f (fun x ↦ stage J k d (B x)) k μ)]
  simp only [mean_score D f B k J μ]
  exact eq

end Proofs.BeeKEM.Security.Live.Phase
