module

public import Proofs.BeeKEM.PPT.Frontier.ScreenIdeal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning
open Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open scoped ENNReal
open Levels Levels.Family Agreement
open Oracle.RandomBits (clipped clipped_le clipped_pos)

namespace ScreenLog

open Common
open Pieces (Each Printed)
open BatchFit.Prune.Filtered.VCD.Input

variable {P : Nat → Suite} {bits m q r h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {u : Plan m r} {z k e j : Nat}
    {D : Phase.Private.Original P bits m σ r} {T : Tagged P bits m q σ r}
    {hh : ∀ z, 0 < h z}

open MeasureTheory
open Levels.Family.Disclosure.Reads
open FairRows
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

variable {f : Setting P bits m q h} {A : Side P bits m q} {B : Nat → Side P bits m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def score (hh : ∀ z, 0 < h z) (S : Setup P bits) (f : Setting P bits m q h)
    (u : Plan m r) (A : Side P bits m q) (X : PublicEvent m) (z k : Nat) : ℝ :=
  mean fun a : Fin (Phase.Private.count r z) ↦
    diff (Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z) (f z) k
      (A a.val z) (S.S z) (fun _ t ↦ Game.Accept k true t ∧ X z k (masked (u z k a) t)))

theorem Stable.score (ok : Stable hh S f u A) (acts : Implements S u A B)
    (lo : 1 ≤ k) (hi : k ≤ q z+2) (X : PublicEvent m) :
    (mean fun a : Fin (Phase.Private.count r z) ↦
      diff (Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z) (f z) k
        (B k a.val z) (S.S z) (fun _ t ↦ Game.Accept k true t ∧ X z k t))) =
      ScreenLog.score hh S f u A X z k := by
  refine congrArg mean (funext fun t ↦ congrArg diff (funext fun b ↦ ?_))
  rw [acts z k lo hi t]
  apply congrArg (Measure.real _)
  ext ω
  change Game.Accept k true (outer hh S f u A z k t ω b) ∧ X z k (outer hh S f u A z k t ω b) ↔
    Game.Accept k true (Joint.run k (Phase.Private.protocol S hh m q z) (f z) (A t.val z) ω b) ∧ _
  rw [← ok.accept lo hi t ω b]
  exact and_congr_right fun hit ↦ iff_of_eq (congrArg (X z k) (ok.aligned lo hi t ω b hit))

theorem Stable.total (ok : Stable hh S f u A) (acts : Implements S u A B)
    (lo : 1 ≤ k) (hi : k ≤ q z+2) :
    (mean fun a : Fin (Phase.Private.count r z) ↦
      diff (Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z) (f z) k
        (B k a.val z) (S.S z) (fun _ ↦ Game.Accept k true))) =
    (mean fun a : Fin (Phase.Private.count r z) ↦
      diff (Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z) (f z) k
        (A a.val z) (S.S z) (fun _ ↦ Game.Accept k true))) := by
  refine congrArg mean (funext fun t ↦ congrArg diff (funext fun b ↦ ?_))
  rw [acts z k lo hi t]
  apply congrArg (Measure.real _)
  ext ω
  exact ok.accept lo hi t ω b

noncomputable def loss (e j : Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : Setting P bits m q h) (u : Plan m r) (A : Side P bits m q) : Residual.Amount :=
  fun z k ↦ score hh S f u A (fun z k t ↦ ¬ Covered q e j z k t) z (clipped q z k)

end ScreenLog

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
