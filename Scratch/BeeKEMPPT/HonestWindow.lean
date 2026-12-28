import Scratch.BeeKEMPPT.HonestExchange

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.HonestSource

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open Lottery.AddressSampler (rank)
open TrialTrace (retry)
open scoped BigOperators NNReal

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Indexed.Family σ}

open Phase.Private Phase.Private.Window Levels.Family
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open scoped ENNReal

section

variable (S : Setup P bits) (W : Wire P) (D N q L : ℕ → ℕ) (A : Indexed.Family σ)
  (z k : ℕ)

theorem original :
    avg (score S W D N q L A z k) = TrialTrace.diagonal S W D N q L A z k := by
  unfold avg TrialTrace.diagonal
  rw [expect_comm]
  refine expect_congr rfl fun ω _ ↦ ?_
  rw [expect_comm]
  refine expect_congr rfl fun b _ ↦ expect_congr rfl fun y _ ↦ expect_congr rfl fun t _ ↦ ?_
  simp only [TrialTrace.arm,expect_sum_comm,score,test,mark]

def joint := avg (exchange S W D N q L A z k one)

theorem close :
    |TrialTrace.diagonal S W D N q L A z k - joint S W D N q L A z k| ≤
      charge S W D N q L A z k := by
  have h := error S W D N q L A z k one (by simp [one])
  have eq : (one : Weight S D N q L z) = 1 := rfl
  rw [eq,one_mul,original] at h
  exact h

end

variable {h : ℕ → ℕ}
variable
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem program (p : Inputs S W m q r) (hk : HKR S W) (err : Negligible S.honestError)
    (hh : ∀ z, 0 < h z) (room : ∀ z, Nat.clog 2 (q z + 2) ≤ h z) (a : Machine.Program) :
    let T := Machine.tagged a (channel S W m) W q r
    let d := Varying.height q
    let n := Scalar.poolSize m q
    let l := TrialTape.length S m q d r
    ∃ B : Indexed.Family TrialRun.Memory, Indexed.Time TrialRun.memCode B ∧
      Record.Original.ImplementsFamily S W T B ∧
      ∃ ε : ℕ → ℝ≥0, Crypto.Negligible ε ∧
        (∀ z k, 1 ≤ k →
          |totalFlex hh S T z k - joint S W d n q l B z (clipped q z k)| ≤ ε z) ∧
        ((∃ η : ℕ → ℝ≥0, Crypto.Negligible η ∧ ∀ z k, 1 ≤ k → k ≤ q z + 2 →
            |joint S W d n q l B z k| ≤ η z) → FlexSecure hh S T) := by
  intro T d n l
  obtain ⟨B,ht,valid,eq,secure⟩ := TrialTrace.program p err hh room a
  obtain ⟨ε,ne,good⟩ := small p hk ht p.size.height
    (TrialTape.count_time p p.size.height) (TrialTape.length_time p p.size.height)
  refine ⟨B,ht,valid,ε,ne,?_,?_⟩
  · intro z k pos
    rw [eq z k pos]
    exact (close S W d n q l B z _).trans (good z _ (clipped_pos q z pos) (clipped_le q z k))
  rintro ⟨η,nt,control⟩
  apply secure
  have bound := (PPT.negligible_iff _).mp (ne.add nt)
  refine ⟨fun z ↦ ((ε z + η z : ℝ≥0) : ℝ),?_,?_⟩
  · simpa only [Pi.add_apply,ENNReal.coe_nnreal_eq] using bound
  intro z k pos up
  let X := TrialTrace.actual S W m q r B z k
  let Y := joint S W d n q l B z k
  change |X| ≤ ((ε z + η z : ℝ≥0) : ℝ)
  rw [NNReal.coe_add]
  have hxy : |X - Y| ≤ ε z := (close S W d n q l B z k).trans (good z k pos up)
  have step : |X| ≤ |X - Y| + |Y| := by
    simpa only [sub_add_cancel] using abs_add_le (X-Y) Y
  exact step.trans (add_le_add hxy (control z k pos up))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.HonestSource
end
