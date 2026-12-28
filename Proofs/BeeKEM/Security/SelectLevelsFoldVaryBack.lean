module

public import Proofs.BeeKEM.Security.SelectLevelsFoldVaryForward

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

def one (M Q : Nat) : Partition M Q 1 := fun _ _ ↦ 0

def code (M Q : Nat) : Classifier (one M Q) := ⟨fun _ _ ↦ ⟨0,1⟩,fun _ _ ↦ rfl⟩

def yes (M : Nat) : EndFilter.Test (User M) := fun _ ↦ ⟨true,1⟩

theorem one_le (grow : Growing U) (z : Nat) : 1 ≤ z^(U z) := by
  simpa only [pow_zero] using pow_mono (Nat.zero_le (U z)) (grow.2.1 z)

theorem is_one (f : Value M) (i : Slot Q) (p : Transcript (User M) → Prop) :
    amount f (one M Q i) p = |f p| := by
  unfold amount
  rw [Fin.sum_univ_one]
  simp [cell,one]

theorem scores (W : Law m) (pq : PolyBound q) (z k d : Nat) :
    kept W pq z k d (yes _) = residual W pq z k d := by
  funext t
  apply propext
  refine ⟨fun h ↦ h.2,fun bad ↦ ⟨⟨?_,rfl⟩,bad⟩⟩
  obtain ⟨_,miss⟩ := bad
  exact miss.1.1

theorem ready_one (high : Bounds g W pq z k d c δ) (pos : 1 ≤ c) :
    ENNReal.ofReal |g z k (Game.Accept k true) - g z k (residual W pq z k d)| ≤ δ := by
  have low := (high (code _ _) 0 (yes _) pos (fun _ _ _ _ ↦ pos)
    (fun _ _ _ ↦ Nat.succ_pos _)).1
  rw [Fin.sum_univ_one,scores] at low
  simpa only [one,cell,EndFilter.scored,yes,and_true,abs_abs] using low

def SomeLevel (g : Score m) (W : Law m) (pq : PolyBound q) :=
  ∀ U, Growing U → ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ d ≤ U z,
    ENNReal.ofReal |g z k (residual W pq z k d)| ≤ ε z

theorem Grouped.some (all : Grouped g W pq) : SomeLevel g W pq := by
  obtain ⟨V,grow,ε,low,ok⟩ := all
  intro U _
  refine ⟨ε,low,fun z k pos cap ↦ ⟨0,Nat.zero_le _,?_⟩⟩
  have free := one_le grow z
  have h := ok z k pos cap (code _ _) 0 (yes _) free (fun _ _ _ _ ↦ free)
    (fun _ _ _ ↦ Nat.succ_pos _) (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _)
  unfold norm cells at h
  rw [Fin.sum_univ_one,scores] at h
  simpa only [one,cell,and_true,abs_abs] using h

theorem restore (ok : Stable g W pq) (some : SomeLevel g W pq) :
    WindowSmall q (fun z k ↦ g z k (Game.Accept k true)) := by
  obtain ⟨U,grow,δ,sd,all⟩ := ok
  obtain ⟨ε,se,low⟩ := some U grow
  refine ⟨_,sd.add se,fun z k pos cap ↦ ?_⟩
  obtain ⟨d,le,small⟩ := low z k pos cap
  have diff := ready_one (all z k pos cap d le) (one_le grow z)
  have split (x y : ℝ) : |x| ≤ |x-y| + |y| := by
    simpa only [sub_add_cancel] using abs_add_le (x-y) y
  exact (ENNReal.ofReal_le_ofReal (split _ _)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add diff small))

end Vary

end Recovery

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
