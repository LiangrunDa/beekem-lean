import Scratch.BeeKEMPPT.LayerCost

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators NNReal

open Phase.Private Phase.Private.Window Levels.Family
open Oracle.RandomBits (clipped)
open scoped ENNReal
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 640000

variable {P : ℕ → Suite} {bits m q r h : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem program (p : Inputs S W m q r) (err : Negligible S.honestError)
    (hh : ∀ z, 0 < h z) (room : ∀ z, Nat.clog 2 (q z + 2) ≤ h z) (a : Machine.Program) :
    let T := Machine.tagged a (channel S W m) W q r
    let D := Varying.height q
    let N := Scalar.poolSize m q
    let L := TrialTape.length S m q D r
    ∃ A : Indexed.Family TrialRun.Memory,
      Indexed.Time TrialRun.memCode A ∧ Record.Original.ImplementsFamily S W T A ∧
      ∀ z k, 1 ≤ k → ∀ b : Fin (D z) → Bool, ∀ s : Family S N L z b,
        ∀ u : Before S N L z → TrialTrace.Seed S z → ℝ, (∀ θ y, |u θ y| ≤ 1) →
        ∀ v : Before S N L z → Holding S N z b → Draw S N z b → ℝ,
        let f := actual S W D N q L A z (clipped q z k) b
        totalFlex hh S T z k = mean f ∧
        (totalFlex hh S T z k - rest f s u v)^2 ≤
          (𝔼 θ, cost (s θ)) * (𝔼 θ, 𝔼 x, (𝔼 d, v θ x d)^2) := by
  intro T D N L
  obtain ⟨A,ht,valid,eq,_⟩ := TrialTrace.program p err hh room a
  refine ⟨A,ht,valid,?_⟩
  intro z k pos b s u hu v f
  have hx : totalFlex hh S T z k = mean f :=
    (eq z k pos).trans (law S W D N q L A z _ b)
  exact ⟨hx, by rw [hx]; exact subtract f s u hu v⟩

end Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit
end
