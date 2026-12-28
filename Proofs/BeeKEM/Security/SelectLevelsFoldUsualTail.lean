module

public import Proofs.BeeKEM.Security.SelectLevelsFoldUsualKi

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

namespace Supported

open Storage.Many (Follows follows)

open ByRequest.Static
open Output (Sub)

namespace Typical

open Attention (Law mass)
variable {W : Law m} {a : Nat}

theorem slow_below (mark : Nat → Nat) :
    ∃ R, Growing R ∧ ∀ d, R (mark d) ≤ d := by
  classical
  let before := fun z n : Nat ↦ ∀ i < n, mark i < z
  let R := fun z ↦ Nat.findGreatest (before z) z
  have mono : Monotone R := by
    intro x y le
    exact Nat.findGreatest_mono (fun _ ok i hi ↦ (ok i hi).trans_le le) le
  have grow (n : Nat) : ∃ l, ∀ z ≥ l, n ≤ R z := by
    let b := (Finset.range n).sup mark
    refine ⟨max n (b+1),?_⟩
    intro z hz
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hz
    apply Nat.le_findGreatest h₁
    exact fun i hi ↦ lt_of_le_of_lt (Finset.le_sup (f := mark) (Finset.mem_range.mpr hi)) h₂
  refine ⟨R,⟨mono,fun z ↦ Nat.findGreatest_le z,grow⟩,?_⟩
  intro d
  have prior : before (mark d) (R (mark d)) :=
    Nat.findGreatest_spec (P := before (mark d)) (Nat.zero_le _) (fun i hi ↦ by omega)
  exact le_of_not_gt (fun gt ↦ lt_irrefl _ (prior d gt))

variable (f : Nat → Nat → Nat → ℝ≥0∞)

def Decreasing (f : Nat → Nat → Nat → ℝ≥0∞) :=
  ∀ ⦃z k d e⦄, 1 ≤ z → 1 ≤ k → d ≤ e → f e z k ≤ f d z k

theorem tail_iff (down : Decreasing f) :
    (∀ a : Nat, ∃ d, Accuracy a (f d)) ↔
    ∀ R, Growing R → UniformSmall (fun z k ↦ f (R z) z k) := by
  constructor
  · intro low R grow
    apply UniformSmall.iff_accuracy.mpr
    intro a
    obtain ⟨d,N,small⟩ := low a
    obtain ⟨M,high⟩ := grow.2.2 d
    refine ⟨max 1 (max N M),?_⟩
    intro z hz k pos
    obtain ⟨one,rest⟩ := max_le_iff.mp hz
    obtain ⟨n,m⟩ := max_le_iff.mp rest
    exact (mul_le_mul_right (down one pos (high z m)) _).trans (small z n k pos)
  intro all a
  by_contra bad
  have miss (d : Nat) : ∃ z ≥ d+1, ∃ k, 1 ≤ k ∧ 1 < (z : ℝ≥0∞)^a * f d z k := by
    by_contra! no
    exact bad ⟨d,d+1,no⟩
  choose mark late witness using miss
  obtain ⟨R,grow,below⟩ := slow_below mark
  obtain ⟨N,small⟩ := (all R grow).accuracy a
  obtain ⟨k,pos,high⟩ := witness N
  have bound := late N
  exact high.not_ge ((mul_le_mul_right (down (by omega) pos (below N)) _).trans
    (small (mark N) (by omega) k pos))

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
