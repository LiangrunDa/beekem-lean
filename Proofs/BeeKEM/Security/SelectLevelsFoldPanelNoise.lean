module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPanelReal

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

def extra (D : Plan M Q c) (p : 0 < u) (k : Nat) :=
  fun t ↦ D.rest p k t ∧ ¬ obstruction p Q k t

def outside (a : Transcript (User M) → Prop) (p : 0 < u) (Q k : Nat) :=
  fun t ↦ Game.Accept k true t ∧ ¬ obstruction p Q k t ∧ ¬ a t

theorem Matches.less {D : Plan M Q c} (ok : Matches Y a p k D) (j : I) :
    extra D p k (Y j false) → outside a p Q k (Y j false) := by
  rintro ⟨miss,clear⟩
  obtain ⟨i,hit,more⟩ := miss
  exact ⟨hit.1,clear,fun good ↦ clear ((ok j good).mp ⟨i,hit,more⟩)⟩

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

def Few (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) (d : Nat) (E : PublicEvent m) :=
  ∃ l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ b,
    z^d * (yes (mark (Z z k) (E z k) b)).card ≤ Fintype.card (J z)

def omitted (D : Plans m q L) : PublicEvent m :=
  fun z k ↦ extra (D z k) (Varying.positive q z) k

def exceptions (q : Nat → Nat) (A₀ : PublicEvent m) : PublicEvent m :=
  fun z k ↦ outside (A₀ z k) (Varying.positive q z) (q z) k

def Sparse (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ d : Nat, ∃ A₀, Grouped q Z A₀ ∧ Few q Z d (exceptions q A₀)

def Approx (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ d : Nat, ∃ L, PolyBound L ∧ ∃ D : Plans m q L, Few q Z d (omitted D)

theorem Few.mono {E F : PublicEvent m} (low : Few q Z d E)
    (sub : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ j b, F z k (Z z k j b) → E z k (Z z k j b)) :
    Few q Z d F := by
  obtain ⟨l,le⟩ := low
  refine ⟨l,fun z hz k pos cap b ↦ le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    (le z hz k pos cap b)⟩
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,(marked _ _ _ _).mpr
    (sub z k pos cap j b ((marked _ _ _ _).mp (mem_filter.mp hj).2))⟩

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
