module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTwinBound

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

namespace Twin

open Neighborhood (Coord value)
open Common.Pack (Labeling)
open PairCount (traceAt)

variable {tag₀ : PairCount.Side I → Slot Q → Fin l}

variable [Fintype I]

theorem least (Y : I → Pair M) (p : 0 < u) (k Q l : Nat) :
    ∃ F₀ : Fin l → Mask M Q, ∀ F₁ : Fin l → Mask M Q,
      (lossSet Y p k F₀).card ≤ (lossSet Y p k F₁).card := by
  classical
  let good := fun n ↦ ∃ F₀ : Fin l → Mask M Q, (lossSet Y p k F₀).card = n
  have ex : ∃ n, good n :=
    ⟨_,fun _ ↦ ⟨fun _ ↦ false,fun _ ↦ false⟩,rfl⟩
  obtain ⟨F₀,eq⟩ := Nat.find_spec ex
  exact ⟨F₀,fun F₁ ↦ eq.trans_le (Nat.find_min' ex ⟨F₁,rfl⟩)⟩

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

abbrev Books (m q L : Nat → Nat) :=
  ∀ z, Nat → Fin (L z) → Mask (m z) (q z)

def FewPairs (q L : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ d : Nat, ∃ t : Nat, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∃ tag₀ : PairCount.Side (J z) → Slot (q z) → Fin (L z),
      z^d * (edges (Z z k) (Varying.positive q z) k tag₀).card ≤ Fintype.card (J z)^2

def Rare (Z : ∀ z, Nat → J z → Pair (m z)) (F₀ : Books m q L) :=
  ∀ d : Nat, ∃ t : Nat, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    z^d * (lossSet (Z z k) (Varying.positive q z) k (F₀ z k)).card ≤ Fintype.card (J z)

theorem FewPairs.rare (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (low : FewPairs q L Z) : ∃ F₀ : Books m q L, Rare Z F₀ := by
  choose F₀ best using fun z k ↦ least (Z z k) (Varying.positive q z) k (q z) (L z)
  obtain ⟨b,n,fee⟩ := pl.mul ((pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1)))
  refine ⟨F₀,fun d ↦ ?_⟩
  obtain ⟨t,few⟩ := low (d*2+b)
  refine ⟨max n t,fun z hz k pos cap ↦ ?_⟩
  obtain ⟨hn,ht⟩ := max_le_iff.mp hz
  obtain ⟨tag₀,small⟩ := few z ht k pos cap
  obtain ⟨F₁,bound⟩ := select (Z z k) (Varying.positive q z) k tag₀
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  rw [pow_add,pow_mul,mul_assoc] at small
  exact (Nat.mul_le_mul_left _ (((Nat.pow_le_pow_left (best z k F₁) 2).trans bound).trans
    (Nat.mul_le_mul_right _ (fee z hn)))).trans small

theorem Rare.few {F₀ : Books m q L} (low : Rare Z F₀) (pos : ∀ z, 0 < L z) :
    FewPairs q L Z := by
  intro d
  obtain ⟨t,ok⟩ := low (d+1)
  refine ⟨max 4 t,fun z hz k lo cap ↦ ?_⟩
  obtain ⟨four,late⟩ := max_le_iff.mp hz
  obtain ⟨tag₀,le⟩ := choose_labels (Z z k) (Varying.positive q z) k (F₀ z k) (pos z)
  refine ⟨tag₀,(Nat.mul_le_mul_left (z^d) le).trans ?_⟩
  let a := (lossSet (Z z k) (Varying.positive q z) k (F₀ z k)).card
  calc
    _ = (z^d*4*a)*Fintype.card (J z) := by unfold a; ring
    _ ≤ (z^(d+1)*a)*Fintype.card (J z) := by rw [pow_succ]; gcongr
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ (ok z late k lo cap)

theorem rare_iff (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (pos : ∀ z, 0 < L z) :
    FewPairs q L Z ↔ ∃ F₀ : Books m q L, Rare Z F₀ :=
  ⟨FewPairs.rare pm pq pl,fun ⟨_,low⟩ ↦ low.few pos⟩

end Twin

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
