module

public import Proofs.BeeKEM.Security.SelectLevelsFoldVaryUniform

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

namespace Recovery

open Attention (Law mass)
open ByRequest
open Share (Point weighted Thin)
open Finset
variable {W : Law m} {R : Nat → Nat} {d : Nat} {ε : Nat → ℝ≥0∞}

namespace Vary

variable {pq : PolyBound q} {U : Nat → Nat}

def Grouped (g : Score m) (W : Law m) (pq : PolyBound q) :=
  ∃ U, Growing U ∧ ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
    ∀ ⦃n : Nat⦄ ⦃part : Partition (m z) (q z) n⦄ (C : Classifier part)
      (i : Slot (q z)) (F : EndFilter.Test (User (m z))),
      n ≤ z^(U z) → C.Within (z^(U z)) → Charged (q z) (z^(U z)) F →
      ∀ d : Fin n → Nat, (∀ j, d j ≤ U z) →
        ENNReal.ofReal |norm (cells g W pq z k (part i) F d)| ≤ ε z

theorem estimate {v w : Fin n → ℝ} {e r : ℝ≥0∞}
    (low : ENNReal.ofReal |norm v| ≤ e)
    (diff : ENNReal.ofReal |norm (fun j ↦ v j - w j)| ≤ r) :
    ENNReal.ofReal |norm w| ≤ e+r := by
  have step : |norm w| ≤ |norm v| + |norm (fun j ↦ v j - w j)| := by
    rw [abs_of_nonneg (positive _),abs_of_nonneg (positive _),abs_of_nonneg (positive _)]
    have cap := (neg_le_abs (norm v - norm w)).trans (perturbs v w)
    linarith
  exact (ENNReal.ofReal_le_ofReal step).trans (ENNReal.ofReal_add_le.trans (add_le_add low diff))

theorem pow_mono {d e z : Nat} (le : d ≤ e) (bound : e ≤ z) : z^d ≤ z^e := by
  by_cases pos : 1 ≤ z
  · exact Nat.pow_le_pow_right pos le
  have eq : d = e := by omega
  rw [eq]

theorem grouped (ok : Stable g W pq) (small : Groups.Tests g q)
    (add : ∀ z k, Additive (g z k)) : Grouped g W pq := by
  obtain ⟨U,grow,δ,sd,cmp⟩ := ok
  obtain ⟨V,rise,ε,se,low⟩ := all_groups small add
  let R := fun z ↦ min (U z) (V z)
  have poly : PolyBound U := ⟨1,0,fun z _ ↦ (grow.2.1 z).trans_eq (pow_one _).symm⟩
  refine ⟨R,Attention.growing_min grow rise,_,se.add (sd.mul_poly (poly.add (PolyBound.const 1))),?_⟩
  intro z k pos cap n part C i F width read cheap d le
  have hi : z^(R z) ≤ z^(V z) := pow_mono (min_le_right ..) (rise.2.1 z)
  have lo : z^(R z) ≤ z^(U z) := pow_mono (min_le_left ..) (grow.2.1 z)
  apply estimate (low z k pos cap C i F (width.trans hi)
    (fun j t len views ↦ (read j t len views).trans hi)
    (fun t len views ↦ (cheap t len views).trans (Nat.succ_le_succ hi)))
  exact Bounds.select (cmp z k pos cap) C i F (width.trans lo)
    (fun j t len views ↦ (read j t len views).trans lo)
    (fun t len views ↦ (cheap t len views).trans (Nat.succ_le_succ lo))
    d (fun j ↦ (le j).trans (min_le_left ..))

end Vary

end Recovery

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
