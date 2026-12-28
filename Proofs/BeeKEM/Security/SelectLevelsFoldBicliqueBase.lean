module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBicliqueBound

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

namespace PairCount

open Policies.Reach (blank)

def extend (U : Menu M Q c) (j : Fin (U.size+1)) : Encoder M Q (M+1+Q) :=
  Fin.cases (Adaptive.Policy.separate (blank M Q).read) (encode U) j

theorem steps (U : Menu M Q c) (j : Fin (U.size+1)) :
    (extend U j).Within (Adaptive.Policy.sepFee M Q (c+(Q+1))) := by
  cases j using Fin.cases with
  | zero =>
    exact Adaptive.Policy.separate_steps (blank M Q).read
      (fun _ _ _ ↦ Nat.le_add_left _ _)
  | succ j =>
    exact Adaptive.Policy.separate_steps (U.read j)
      (fun t len views ↦ (U.fee j t len views).trans (Nat.le_add_right ..))

variable (Y : I → Pair M) (p : 0 < u) (k : Nat) (B₀ : Plan M Q c)

noncomputable def base (B₀ : Plan M Q c) := pack B₀.menu B₀.width

noncomputable def assign :
    Assignment Y p k (extend (base B₀)) 1 := by
  classical
  refine ⟨fun x r i _ ↦ (0,?_)⟩
  let t := traceAt Y x
  exact if e : ∃ j, Covers (((base B₀).entry j).atLog (record r.val t)) p k i t
    then (Classical.choose e).succ else 0

theorem fits {x : Side I} (run : Replay.RealLog Q p k (traceAt Y x))
    (ok : ¬ extra B₀ p k (traceAt Y x)) :
    Biclique.Fits (needs (assign Y p k B₀)) (forbids (assign Y p k B₀)) ∅ x := by
  classical
  intro v
  refine ⟨?_,fun _ ↦ notMem_empty _⟩
  rintro ⟨r,i,h,_,mem⟩
  let t := traceAt Y x
  have ex : ∃ j, Covers (((base B₀).entry j).atLog (record r.val t)) p k i t := by
    by_contra no
    apply ok
    refine ⟨⟨i,h.2.1,r,h.2.2,Native.present_of_hit run h.2.1,?_⟩,h.1⟩
    rintro ⟨j,hit⟩
    obtain ⟨w,eq⟩ := inside B₀.menu B₀.width (B₀.tag r t) j
    apply no
    have lift : Covers (((B₀.menu (B₀.tag r t)).entry j).atLog (record r.val t)) p k i t := hit
    rw [← eq] at lift
    exact ⟨w,lift⟩
  have flip := unchanged ((base B₀).read (Classical.choose ex)) (record r.val t)
    (Classical.choose_spec ex)
  have selected : (assign Y p k B₀).atRequest x r i h = (0,(Classical.choose ex).succ) := by
    simp only [assign,t,ex,dite_true]
  rw [selected] at mem
  change v.2 ∈ (inspected (encode (base B₀) (Classical.choose ex)) (record r.val t)).invert p k i t at mem
  rw [encode,flip] at mem
  exact (notMem_empty _ mem).elim

end PairCount

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
