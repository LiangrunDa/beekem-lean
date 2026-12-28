module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPickSmall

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

structure Plan (m q c : Nat) where
  size : Nat
  tag : Partition m q size
  program : Classifier tag
  menu : Fin size → Menu m q c
  width : size ≤ c
  read : program.Within c

def Plan.pad {l : Nat} (P : Plan M Q c) (le : c ≤ l) : Plan M Q l :=
  ⟨P.size,P.tag,P.program,fun j ↦ Recovery.pad le (P.menu j),P.width.trans le,
    fun r t len views ↦ (P.read r t len views).trans le⟩

def Plan.rest (P : Plan M Q c) (p : 0 < u) (k : Nat) :=
  fun t ↦ missed P.menu p k t P.tag

abbrev Rule (m q : Nat → Nat) := ∀ z, Nat → ∀ c, 1 ≤ c → Plan (m z) (q z) c

def One (g : Score m) (q : Nat → Nat) (A : Rule m q) :=
  ∀ U, Growing U → ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
    ∃ c ≤ z^(U z), ∃ pos : 1 ≤ c,
      ENNReal.ofReal |g z k ((A z k c pos).rest (Varying.positive q z) k)| ≤ ε z

theorem Small.rule (low : Small g q) (A : Rule m q) : One g q A := by
  obtain ⟨V,rise,ε,negl,all⟩ := low
  intro U grow
  refine ⟨ε,negl,fun z k pos cap ↦ ?_⟩
  let c := z^(min (V z) (U z))
  have free : 1 ≤ c := Recovery.Vary.one_le (Attention.growing_min rise grow) z
  let D := A z k c free
  refine ⟨c,Recovery.Vary.pow_mono (min_le_right ..) (grow.2.1 z),free,?_⟩
  have hi := all z k pos cap c (Recovery.Vary.pow_mono (min_le_left ..) (rise.2.1 z))
    (Recovery.Vary.code _ _) D.program 0 (Recovery.Vary.yes _) D.menu free
    (fun _ _ _ _ ↦ free) D.width D.read (fun _ _ _ ↦ Nat.succ_pos _)
  rw [always,Recovery.Vary.is_one,abs_abs] at hi
  exact hi

theorem single (ok : Compared g q z k c δ) (pos : 1 ≤ c) (D : Plan (m z) (q z) c) :
    ENNReal.ofReal |g z k (Game.Accept k true) - g z k (D.rest (Varying.positive q z) k)| ≤ δ := by
  have h := (ok (Recovery.Vary.code _ _) D.program 0 (Recovery.Vary.yes _) D.menu
    pos (fun _ _ _ _ ↦ pos) D.width D.read (fun _ _ _ ↦ Nat.succ_pos _)).1
  rw [Fin.sum_univ_one,always] at h
  simp only [Recovery.Vary.one,cell,EndFilter.scored,Recovery.Vary.yes,and_true,abs_abs] at h
  exact h

theorem restore (ok : Uniform g q) {A : Rule m q} (rule : One g q A) :
    WindowSmall q (fun z k ↦ g z k (Game.Accept k true)) := by
  obtain ⟨U,grow,δ,sd,all⟩ := ok
  obtain ⟨ε,se,low⟩ := rule U grow
  refine ⟨_,sd.add se,fun z k pos cap ↦ ?_⟩
  obtain ⟨c,le,hc,small⟩ := low z k pos cap
  have diff := single (all z k pos cap) (hc.trans le) ((A z k c hc).pad le)
  have split (x y : ℝ) : |x| ≤ |x-y| + |y| := by
    simpa only [sub_add_cancel] using abs_add_le (x-y) y
  exact (ENNReal.ofReal_le_ofReal (split _ _)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add diff small))

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
