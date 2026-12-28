module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPanelMenu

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

def Batch (Y : I → Pair M) (a : Transcript (User M) → Prop) (p : 0 < u) (k : Nat)
    (C : Fin w → Encoder M Q N) (b : Nat) :=
  let f := demand Y p k C
  (∀ x, wanted Y a p k x → Adaptive.CommonBits.possible f x) ∧
    Adaptive.CommonBits.test f (wanted Y a p k) b (N+2)

def Matches (Y : I → Pair M) (a : Transcript (User M) → Prop) (p : 0 < u)
    (k : Nat) (D : Plan M Q c) :=
  ∀ j, a (Y j false) → (D.rest p k (Y j false) ↔ obstruction p Q k (Y j false))

theorem make_matches (run : ∀ j, Replay.RealLog Q p k (Y j false)) (fast : ∀ j, (C j).Within d)
    (F₀ : Fin l → BitsAt N)
    (serve : ∀ x, wanted Y a p k x →
      ∃ e, Adaptive.CommonBits.serves (demand Y p k C) (F₀ e) x) :
    Matches Y a p k (make C F₀ fast) := by
  intro j keep
  refine ⟨?_,obstructed (run j) _⟩
  rintro ⟨i,hit,r,seen,_,miss⟩
  by_contra clear
  let x : Vertex I Q := (j,r,i)
  obtain ⟨e,yes⟩ := serve x ⟨keep,clear,hit,seen⟩
  obtain ⟨v,good⟩ := (demand_iff C x (run j) hit (F₀ e)).mp yes
  apply miss
  refine ⟨index Q w l (i,v,e),?_⟩
  change Covers (((menu C F₀ fast).entry (index Q w l (i,v,e))).atLog
    (record r.val (Y j false))) p k i (Y j false)
  rw [at_index]
  exact good

theorem Batch.plan (ok : Batch Y a p k C b) (pos : 0 < b)
    (run : ∀ j, Replay.RealLog Q p k (Y j false)) (fast : ∀ j, (C j).Within d) :
    ∃ D : Plan M Q (budget M Q N w (Adaptive.CommonBits.width N w b) d),
      Matches Y a p k D := by
  obtain ⟨F₀,serve⟩ := Adaptive.CommonBits.directory pos ok.1 ok.2
  exact ⟨make C F₀ fast,make_matches run fast F₀ serve⟩

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
