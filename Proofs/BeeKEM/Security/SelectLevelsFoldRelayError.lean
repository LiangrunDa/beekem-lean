module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBiasResult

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

namespace Balance

variable {p : PublicEvent m}

open Concentration

def disagree {X : Type} (p e : X → Prop) (x : X) :=
  (p x ∧ ¬ e x) ∨ (e x ∧ ¬ p x)

def mismatch (p e : PublicEvent m) : PublicEvent m :=
  fun z k ↦ disagree (p z k) (e z k)

def Acceptable (W : Law m) (q : Nat → Nat) (p : PublicEvent m) :=
  UniformSmall (mass q W (mismatch (conflict m q) p))

section
variable {X : Type} {F : (X → Prop) → ℝ} {μ : Weights X}

theorem split_common (add : Additive F) (p e : X → Prop) :
    F p = F (fun x ↦ p x ∧ e x) + F (fun x ↦ p x ∧ ¬ e x) := by
  rw [← add.2 _ _ (fun x no yes ↦ no.2 yes.2)]
  exact congrArg F (funext fun x ↦ propext (by tauto))

theorem disagreement (add : Additive F) (p e : X → Prop)
    (one : ENNReal.ofReal |F (fun x ↦ p x ∧ ¬ e x)| ≤ μ.value (fun x ↦ p x ∧ ¬ e x))
    (two : ENNReal.ofReal |F (fun x ↦ e x ∧ ¬ p x)| ≤ μ.value (fun x ↦ e x ∧ ¬ p x)) :
    ENNReal.ofReal |F p - F e| ≤ μ.value (disagree p e) := by
  have eq : (fun x ↦ p x ∧ e x) = (fun x ↦ e x ∧ p x) :=
    funext fun x ↦ propext and_comm
  have le : ENNReal.ofReal |F p - F e| ≤
      μ.value (fun x ↦ p x ∧ ¬ e x) + μ.value (fun x ↦ e x ∧ ¬ p x) := by
    rw [split_common add p e,split_common add e p,eq,add_sub_add_left_eq_sub]
    refine le_trans ?_ (add_le_add one two)
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
  rw [μ.split (disagree p e) p]
  exact le.trans (add_le_add (μ.mono fun _ h ↦ ⟨.inl h,h.1⟩)
    (μ.mono fun _ h ↦ ⟨.inr h,h.2⟩))

end

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
