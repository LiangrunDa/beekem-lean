module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRescueStable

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

def Simultaneous (g : Score m) (W : Law m) (pq : PolyBound q) :=
  ∃ U, Growing U ∧ ∀ V, Growing V → (∀ z, V z ≤ U z) →
    ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
      ∀ d, V z ≤ d → d ≤ U z →
        Bounds g W pq z k d (z^(U z)) (ε z) ∧
        Strict W pq z k d (ε z) ∧ Minimum W pq z k d (ε z)

variable {pq : PolyBound q}

theorem Stable.simultaneous (good : Stable g W pq) : Simultaneous g W pq := by
  obtain ⟨U,rise,ε,small,high⟩ := good
  refine ⟨U,rise,fun _ grow _ ↦ ?_⟩
  obtain ⟨δ,low,ok⟩ := uniform W pq grow
  refine ⟨_,small.add low,fun z k pos cap d lo hi ↦ ?_⟩
  have few : Strict W pq z k d (ε z + δ z) := fun B ↦ ((ok z k pos d lo).1 B).trans le_add_self
  refine ⟨?_,few,few.minimum⟩
  intro n part C i F width read fee
  obtain ⟨a,b⟩ := high z k pos cap d hi C i F width read fee
  exact ⟨a.trans le_self_add,b.trans le_self_add⟩

def AtOneScale (g : Score m) (W : Law m) (pq : PolyBound q) :=
  ∃ U, Growing U ∧ ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
    Bounds g W pq z k (U z) (z^(U z)) (ε z) ∧
    Strict W pq z k (U z) (ε z) ∧ Minimum W pq z k (U z) (ε z)

theorem Simultaneous.one (good : Simultaneous g W pq) : AtOneScale g W pq := by
  obtain ⟨U,grow,all⟩ := good
  obtain ⟨ε,small,low⟩ := all U grow (fun _ ↦ le_rfl)
  exact ⟨U,grow,ε,small,fun z k pos cap ↦ low z k pos cap _ le_rfl le_rfl⟩

end Recovery

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
