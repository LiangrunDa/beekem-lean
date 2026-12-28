module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSwitcher

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Output

open Attention (Law)
open Cutoff (vote)
open Many.Trees.Signed.Leaf.Pack.Column (flex_weight raw_weight)
open Pinned (selectFlex selectRaw)

structure Trials (m : Nat → Nat) where
  Item : Nat → Type
  hit : ∀ z, Nat → Item z → Transcript (User (m z)) → Prop

variable (F : Trials m) (w : Schedule q) (W : Law m) (a b : Nat)

def Thin (D : Condition m q) : Prop :=
  ∀ (z : Nat) j, (z : ℝ≥0∞)^(a*b+b) *
    (W z (w.win z)).value (fun t ↦ excluded D z (w.win z) t ∧ F.hit z (w.win z) j t) ≤ 1

def Sparse (g : Nat → ℝ≥0∞) : Prop :=
  ∀ (z : Nat) j, (z : ℝ≥0∞)^b *
    (W z (w.win z)).value (fun t ↦ t.guess = true ∧ F.hit z (w.win z) j t) ≤ (g z)^b

def loud (a : Nat) (g : Nat → ℝ≥0∞) (z : Nat) : Prop := 1 < (z : ℝ≥0∞)^a * g z

open Classical in
noncomputable def enable (a : Nat) (g : Nat → ℝ≥0∞) (z : Nat) : Bool :=
  decide (1 ≤ z ∧ loud a g z)

open Classical in
theorem enabled {g : Nat → ℝ≥0∞} {a z : Nat} :
    enable a g z = true ↔ 1 ≤ z ∧ loud a g z := decide_eq_true_iff

theorem rescale {a b z : Nat} {x y : ℝ≥0∞}
    (pos : 1 ≤ z) (big : 1 < (z : ℝ≥0∞)^a * y)
    (low : (z : ℝ≥0∞)^(a*b+b) * x ≤ 1) : (z : ℝ≥0∞)^b * x ≤ y^b := by
  apply (ENNReal.mul_le_mul_iff_right
    (show (z : ℝ≥0∞)^(a*b) ≠ 0 by positivity) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top z))).mp
  rw [← mul_assoc,← pow_add,pow_mul (z : ℝ≥0∞) a b,← mul_pow]
  exact low.trans (one_le_pow₀ big.le)

theorem rescaled {g r : Nat → ℝ≥0∞} (V : Law m)
    (low : ∀ (z : Nat) j, (z : ℝ≥0∞)^(a*b+b) *
      (W z (w.win z)).value (fun t ↦ t.guess = true ∧ F.hit z (w.win z) j t) ≤ 1)
    (same : ∀ z, enable a g z = true → r z = g z)
    (part : ∀ z (p : Transcript (User (m z)) → Prop), (∀ t, p t → t.guess = true) →
      (V z (w.win z)).value p =
        (W z (w.win z)).value (fun t ↦ p t ∧ enable a g z = true)) :
    Sparse F w V b r := by
  intro z j
  rw [part z _ (fun _ hit ↦ hit.1)]
  by_cases on : enable a g z = true
  · rw [same z on]
    obtain ⟨pos,big⟩ := enabled.mp on
    apply rescale pos big
    exact (mul_le_mul_right ((W z _).mono fun _ h ↦ h.1) _).trans (low z j)
  simp only [on,Bool.false_eq_true,and_false,(W z (w.win z)).empty,mul_zero,zero_le]

theorem thin_after {D : Condition m q} (pq : PolyBound q) (thin : Thin F w W a b D)
    (V : Law m)
    (part : ∀ z (p : Transcript (User (m z)) → Prop), (∀ t, p t → t.guess = true) →
      (V z (w.win z)).value p =
        (W z (w.win z)).value (fun t ↦ p t ∧ ((gate D pq).run z (w.win z) t).value = true)) :
    ∀ (z : Nat) j, (z : ℝ≥0∞)^(a*b+b) *
      (V z (w.win z)).value (fun t ↦ t.guess = true ∧ F.hit z (w.win z) j t) ≤ 1 := by
  intro z j
  rw [part z _ (fun _ hit ↦ hit.1)]
  exact (mul_le_mul_right ((W z _).mono fun _ hit ↦
    ⟨(gate_eq D pq _ _ _).mp ⟨hit.1.1,hit.2⟩,hit.1.2⟩) _).trans (thin z j)

end Output

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
