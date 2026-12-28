import Scratch.BeeKEMPPT.ScalarOriginal
import Scratch.BeeKEMPPT.Research.global.TrialValid
import Proofs.BeeKEM.PPT.Frontier.MachineTime

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar

open IdealSecret Live Live.Wide Live.Wide.Select Phase.Private Phase.Private.Window
open PPT PPT.Frontier PPT.Frontier.Fields Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal ENNReal

variable {P : ℕ → Suite} {bits m q r h : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {τ : ℕ → Type}
    {T : Tagged P bits m q τ r}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 580000

open Levels.Family

theorem client_bound (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (err : Negligible S.honestError) (hh : ∀ z, 0 < h z)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (client : FlexClient (channel S W m) W T) :
    ∃ (copies : ℕ → ℕ) (hn : ComputableInPolyTime copies encUnary encUnary),
      let H := Record.Machine.bundle S W (Varying.height q) (poolSize m q) copies
      let S' := setup S H
      let W' := wire S H W
      let pp := inputs p (Record.Machine.program p p.size.height
        (TrialTape.count_time p p.size.height) hn) hn
      ∃ (_ : Boxes pp) (Z : Test → Bool) (u : ℕ → ℕ),
        Time Z ∧ ComputableInPolyTime u encUnary encUnary ∧
        HKR S' W' ∧ SingleCPA S' W' ∧ Negligible S'.honestError ∧
        (∀ z k, 1 ≤ k → (totalFlex hh S T z k)^2 ≤
          ((q z + 1 : ℕ) : ℝ) * ((Indexed.count (q z) : ℝ) * mean S' W' Z u z)) ∧
        (Cslib.Crypto.Negligible (fun z => ‖mean S' W' Z u z‖₊) → FlexSecure hh S T) := by
  obtain ⟨B,fast,exactly⟩ := TrialRun.stages p client
  exact reduce p hk se err hh room T fast exactly.sim

theorem program_bound (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (err : Negligible S.honestError) (hh : ∀ z, 0 < h z)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (a : Machine.Program) :
    let T := Machine.tagged a (channel S W m) W q r
    ∃ (copies : ℕ → ℕ) (hn : ComputableInPolyTime copies encUnary encUnary),
      let H := Record.Machine.bundle S W (Varying.height q) (poolSize m q) copies
      let S' := setup S H
      let W' := wire S H W
      let pp := inputs p (Record.Machine.program p p.size.height
        (TrialTape.count_time p p.size.height) hn) hn
      ∃ (_ : Boxes pp) (Z : Test → Bool) (u : ℕ → ℕ),
        Time Z ∧ ComputableInPolyTime u encUnary encUnary ∧
        HKR S' W' ∧ SingleCPA S' W' ∧ Negligible S'.honestError ∧
        (∀ z k, 1 ≤ k → (totalFlex hh S T z k)^2 ≤
          ((q z + 1 : ℕ) : ℝ) * ((Indexed.count (q z) : ℝ) * mean S' W' Z u z)) ∧
        (Cslib.Crypto.Negligible (fun z => ‖mean S' W' Z u z‖₊) → FlexSecure hh S T) := by
  exact client_bound p hk se err hh room
    (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar
