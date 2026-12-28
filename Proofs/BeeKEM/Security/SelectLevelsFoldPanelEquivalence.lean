module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPanelNoise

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
variable {I : Type}

namespace Panel

open Adaptive (Encoder)
open Adaptive.CommonBits (BitsAt Pattern)
open PartialCover (Directory)

variable {N w b d : Nat} {Y : I → Pair M} {a : Transcript (User M) → Prop}
    {C : Fin w → Encoder M Q N} {t : Transcript (User M)} {i : Slot Q}

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

theorem sparse_iff (pm : PolyBound m) (pq : PolyBound q) (run : Realized q Z)
    (lift : ∀ z k i b, ∃ j, Z z k j false = Z z k i b) :
    Sparse q Z ↔ Approx q Z := by
  constructor
  · intro low d
    obtain ⟨A₀,test,err⟩ := low d
    obtain ⟨L,pl,D,keep⟩ := test.covered pm pq run
    refine ⟨L,pl,D,err.mono ?_⟩
    intro z k pos cap j b
    obtain ⟨u,eq⟩ := lift z k j b
    rw [← eq]
    exact (keep z k pos cap).less u
  intro low d
  obtain ⟨L,pl,D,few⟩ := low d
  let A₀ : PublicEvent m := fun z k t ↦ ¬ omitted D z k t
  refine ⟨A₀,Covered.grouped pm pq run ⟨L,pl,D,?_⟩,few.mono ?_⟩
  · intro z k _ _ j good
    exact ⟨fun missed ↦ by_contra fun h ↦ good ⟨missed,h⟩,obstructed (run z k j) _⟩
  intro z k _ _ j b excluded
  exact not_not.mp excluded.2.2

theorem all (ok : Grouped q Z (fun _ _ _ ↦ True)) : Sparse q Z := by
  refine fun d ↦ ⟨_,ok,0,fun z _ k _ _ b ↦ ?_⟩
  have h : yes (mark (Z z k) (exceptions q (fun _ _ _ ↦ True) z k) b) = ∅ := by
    ext i
    simp [yes,marked,exceptions,outside]
  rw [h,card_empty,mul_zero]
  exact Nat.zero_le _

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
