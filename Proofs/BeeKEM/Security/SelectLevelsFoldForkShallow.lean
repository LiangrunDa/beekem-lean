module

public import Proofs.BeeKEM.Security.SelectLevelsFoldForkSparse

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

namespace Rank

open Branching (tree missed fits width child)
variable {U : I → Transcript (User M)} {e : Nat} {allHits : Bool} {F₀ : Fin l → Mask M Q}

theorem pad [Fintype I] (le : Branching.width (size M Q) d ≤ l)
    (no : ¬ forks U p Q k allHits e d) :
    ∃ F₀ : Fin l → Mask M Q, (losses U p k allHits F₀).card ≤ size M Q ^ d * e := by
  classical
  obtain ⟨F,h⟩ := cover no
  let : Nonempty (Mask M Q) := ⟨⟨fun _ ↦ false,fun _ ↦ false⟩⟩
  obtain ⟨G,surj⟩ := PartialCover.enumerate (n := l) (univ.image F)
    (card_image_le.trans (by rw [card_univ,Fintype.card_fin]; exact le))
  refine ⟨G,(card_le_card ?_).trans h⟩
  intro x hx
  obtain ⟨i,hit,away⟩ := losses_iff.mp hx
  refine losses_iff.mpr ⟨i,hit,?_⟩
  rintro ⟨j,ok⟩
  obtain ⟨v,eq⟩ := surj _ (mem_image_of_mem _ (mem_univ j))
  exact away ⟨v,eq.symm ▸ ok⟩

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

open Typical.Balance (conflict)
open Typical.Balance.Coverage (misses Tracks)
open Attention (mass)

variable {height₀ : Nat → Nat} {plan : Books m q L}

def Shallow (q height₀ : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ a : Nat, ∃ t : Nat, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∃ e, z^a * e ≤ Fintype.card (J z) ∧
      ¬ forks (traceAt (Z z k)) (Varying.positive q z) (q z) k allHits e (height₀ z)

def budget (m q height₀ : Nat → Nat) (z : Nat) := size (m z) (q z) ^ height₀ z

theorem positive (m q height₀ : Nat → Nat) (z : Nat) : 0 < budget m q height₀ z :=
  Nat.zero_lt_of_lt (width_lt ..)

theorem constant (pm : PolyBound m) (pq : PolyBound q) (d : Nat) :
    PolyBound (budget m q (fun _ ↦ d)) := by
  unfold budget
  induction d with
  | zero => simpa only [pow_zero] using PolyBound.const 1
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul ((pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1)))

theorem Shallow.books (ok : Shallow q height₀ allHits Z) (pay : PolyBound (budget m q height₀)) :
    ∃ plan : Books m q (budget m q height₀), SparseLoss Z allHits plan := by
  choose plan best using fun z k ↦ least_loss (traceAt (Z z k)) (Varying.positive q z) k (q z)
    (budget m q height₀ z) allHits
  obtain ⟨b,n,cost⟩ := pay
  refine ⟨plan,fun a ↦ ?_⟩
  obtain ⟨t,few⟩ := ok (a+b)
  refine ⟨max n t,fun z hz k pos cap ↦ ?_⟩
  obtain ⟨hn,ht⟩ := max_le_iff.mp hz
  obtain ⟨e,small,no⟩ := few z ht k pos cap
  obtain ⟨F,miss⟩ := pad (width_lt ..).le no
  rw [pow_add,mul_assoc] at small
  exact (Nat.mul_le_mul_left _ (((best z k F).trans miss).trans
    (Nat.mul_le_mul_right e (cost z hn)))).trans small

end Rank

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
