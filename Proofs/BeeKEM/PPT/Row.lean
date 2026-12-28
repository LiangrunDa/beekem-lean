module

public import Proofs.BeeKEM.PPT.Core

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Levels Levels.Family
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Phase.Learning
open Lottery.Retry (mean mean_const)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem singleRow_residual (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (Y : Training.Panel.Players P bits m q)
    (never : ∀ a j z u, Wide.NeverCompromise (Y a j z u)) :
    (singleRow m q).residual hh S f r Y = fun _ _ ↦ 0 := by
  have passes (a j z : Nat) (ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) (b : Bool) :
      (singleRow m q).Pass j z a (Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b) := by
    refine Book.register (Replayed.derived _ _ _ _ _ _ _) ⟨0, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
    intro u v hit
    exact (Phase.Traffic.LongWindow.absence ((protocol S hh m q z).derived (f z)).game a ω
      (fun _ ↦ b) (never a j z (Derived.tags ω.1)) u v hit).elim
  funext z k
  unfold Book.residual Phase.Randomize.avg
  refine (congrArg mean (funext fun j ↦ ?_)).trans (mean_const (Phase.Private.positive r z) 0)
  simp [Book.lost, BatchFit.Prune.Cap.amount, passes, diff]

theorem flex_zero (S : Setup P bits) (T : Tagged P bits m q σ r) :
    (singleRow m q).residual (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
      (fun a ↦ flexPlayer (flexView S T a)) = fun _ _ ↦ 0 := by
  apply singleRow_residual
  intro a j z ids
  rw [flexView, Disclosure.flex_player]
  exact Veil.never _

theorem raw_zero (S : Setup P bits) (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r) :
    (singleRow m q).residual (Varying.positive q) S (fun _ ↦ Data.unchanged) r
      (fun a j z _ ↦ rawPlayer q (rawView S q A a) j z) = fun _ _ ↦ 0 := by
  apply singleRow_residual
  intro a j z ids
  rw [rawView, Disclosure.raw_player]
  exact Veil.never _

end Proofs.BeeKEM.Security.PPT
