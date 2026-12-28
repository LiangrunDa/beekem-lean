module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileShiftAccuracy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Sampler

variable (G : Sampler m q r s L W) (d : Nat → Nat)
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X Y : Nat → Derived.Actors P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

namespace Profile

open Lottery.Retry (hits mean_diff)
open Counting (Tickets)
open scoped ENNReal

variable (hd : ∀ z, 0 < d z)

namespace Shift

variable (only : Bool)

noncomputable def target (r : Nat → Nat) (p : Amount) : Amount :=
  if only then fun z k ↦ p z k - outside hh S f X r z k else p

include hd in
theorem relative {p : Amount} (same : Residual.Close p (remainder G d hh S f X)) :
    Residual.Close (target hh S f X only r p) (value G d hh S f X only) := by
  cases only
  · exact same
  change UniformSmall (magnitude (fun z k ↦
    p z k - outside hh S f X r z k - inside G d hh S f X z k))
  simpa only [← result G d hh S f X hd, sub_sub_sub_cancel_right] using
    (show UniformSmall (magnitude (fun z k ↦ p z k - remainder G d hh S f X z k)) from same)

theorem select {p : Amount} (test : ∀ v i, ∃ c, Residual.Close p c ∧ Accuracy i (excess v c)) :
    UniformSmall (magnitude p) := by
  have lower (v : Bool) : Residual.Lower (turn v p) := by
    apply Residual.Lower.of_upTo
    intro i
    obtain ⟨c,eq,s⟩ := test v i
    exact ⟨_,s,(turn_close v eq).deficit.trans (slack v c)⟩
  exact Residual.paired (a := p) (c := turn true p) (fun _ _ _ ↦ rfl)
    (lower false) (lower true)

theorem conclude {p : Amount}
    (test : ∀ v i, ∃ B : Options m q r,
      Residual.Close p (remainder B.G B.d hh S f X) ∧
        At B.G B.d hh S f X only v i) :
    UniformSmall (magnitude (target hh S f X only r p)) := by
  apply select
  intro v i
  obtain ⟨B,ok,matched⟩ := test v i
  exact ⟨_,relative B.G B.d hh S f X B.hd only ok,
    accuracy B.G B.d hh S f X only v i matched B.hd⟩

end Shift

end Profile

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
