module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTapeTable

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

namespace Choice

open Finset
variable {u l : Nat} {p : 0 < u} {tag : Partition M Q l}
    {B : Fin l → Menu M Q c}

namespace Census

open Phase.Learning Phase.Learning.BatchFit.Prune
open Lottery.Retry (mean)
open Tally (yes portion margin)
open Joint (Pair)
variable {I : Type} [Fintype I]

theorem mean_portion (pos : 0 < u) (a : Fin u × I → Bool) :
    ENNReal.ofReal (portion a) =
      (∑ j : Fin u, ENNReal.ofReal (portion fun i ↦ a (j,i))) / u := by
  have hu : (0 : ℝ) < u := by exact_mod_cast pos
  rw [Phase.Private.portion_prod,mean,ENNReal.ofReal_div_of_pos hu,ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg]
  intro j _
  unfold portion
  positivity

theorem Exact.join (pos : 0 < u)
    {Y : Fin u → I → Pair M} {W : Fin u → Concentration.Weights (Transcript (User M))}
    {s : Fin u → (Transcript (User M) → Prop) → ℝ}
    (eq : ∀ j, Exact n (Y j) (W j) (s j)) :
    Exact n (fun i : Fin u × I ↦ Y i.1 i.2) (Many.blend pos W) (fun E ↦ mean fun j ↦ s j E) := by
  constructor
  · intro E
    rw [Phase.Private.margin_prod]
    exact congrArg mean (funext fun j ↦ (eq j).signed E)
  · intro E
    have line (j : Fin u) := (eq j).mass E
    by_cases hz : n = 0
    · simp [Many.blend,line,Registration.active,hz]
    simp only [Many.blend,line,Registration.active,ite_eq_right hz,sum_add_distrib,ENNReal.add_div,
      mean_portion pos]
    rfl
  · rintro ⟨a,i⟩ b
    obtain ⟨j,hj⟩ := (eq a).covered i b
    exact ⟨(a,j),hj⟩

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
