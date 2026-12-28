module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLocalGroupMass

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

namespace UniformTests

namespace Certificates

namespace Local

open Wide.Select.Meter (Classifier)

variable {M Q n c : Nat} {F H : EndFilter.Test (User M)} {part : Partition M Q n}
    {g : Score m} {δ : ℝ≥0∞}

def Rate (g : Score m) (q : Nat → Nat) (z k c : Nat) (δ : ℝ≥0∞) :=
  ∀ F : EndFilter.Test (User (m z)), Charged (q z) (charge c) F →
    supported m q z k c F → gain (g z k) k F ≤ δ

def Comparison (g : Score m) (q : Nat → Nat) (z k c : Nat) (δ : ℝ≥0∞) :=
  ∀ ⦃n : Nat⦄ ⦃part : Partition (m z) (q z) n⦄ (C : Classifier part)
    (i : Slot (q z)) (F H : EndFilter.Test (User (m z))),
      n ≤ c → C.Within c → Charged (q z) c F → Charged (q z) c H →
      supported m q z k c (joint F H) →
      ENNReal.ofReal |distance (g z k) (part i) F H k| ≤ δ ∧
      ENNReal.ofReal |amount (g z k) (part i) (EndFilter.scored F k) -
        amount (g z k) (part i) (rest F H k)| ≤ δ

def Simultaneous (g : Score m) (q : Nat → Nat) :=
  ∃ R, Growing R ∧ ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
    Comparison g q z k (z^(R z)) (ε z)

theorem Rate.compare (high : Rate g q z k c δ) (add : Additive (g z k)) :
    Comparison g q z k c (δ+δ) := by
  intro n part C i F H width read left right ok
  let sign := Spot.sign (cell (g z k) (part i) (EndFilter.scored (joint F H) k))
  have low (b : Bool) := high _ (pays width read left right i sign b) (serves C i sign b ok)
  have small : ENNReal.ofReal |distance (g z k) (part i) F H k| ≤ δ+δ := by
    rw [by_sign _ _ _ _ C i add]
    exact (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans
      (ENNReal.ofReal_add_le.trans (add_le_add (low true) (low false)))
  exact ⟨small,(ENNReal.ofReal_le_ofReal ((change _ _ _ _ _).trans (le_abs_self _))).trans small⟩

theorem scales (test : Tested g q (supported m q)) (add : ∀ z k, Additive (g z k))
    (cost : Nat → Nat → Nat) (poly : ∀ d : Nat, PolyBound (fun z ↦ cost z (z^d))) :
    ∃ R, Growing R ∧ ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
      Comparison g q z k (cost z (z^(R z))) (ε z) := by
  let budget := fun (d z : Nat) ↦ cost z (z^d)
  obtain ⟨R,grow,ε,small,high⟩ := slow_limit
    (fun d ↦ peak g q (supported m q) (fun z ↦ charge (budget d z)) (budget d))
    (fun d ↦ test.peak_small (available m q) (charge_poly (poly d)) (poly d))
  refine ⟨R,grow,_,small.add small,fun z k pos cap ↦ Rate.compare ?_ (add z k)⟩
  intro F cheap good
  apply le_trans _ (high z k pos)
  dsimp only [peak]
  rw [show clipped q z k = k from min_eq_left cap]
  let U := cost z (z^(R z))
  exact le_iSup (fun i : Item q (supported m q) z k (charge U) U ↦ gain (g z k) k i.val)
    (⟨F,cheap,good⟩ : Item q (supported m q) z k (charge U) U)

theorem simultaneous (test : Tested g q (supported m q)) (add : ∀ z k, Additive (g z k)) :
    Simultaneous g q :=
  scales test add (fun _ c ↦ c) (fun d ↦ ⟨d,0,fun _ _ ↦ le_rfl⟩)

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
