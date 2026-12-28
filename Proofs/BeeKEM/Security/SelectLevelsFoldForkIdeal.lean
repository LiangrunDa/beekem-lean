module

public import Proofs.BeeKEM.Security.SelectLevelsFoldForkTransport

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

variable [Fintype I]

theorem lift {I' : Type} [Fintype I'] {U' : I' → Transcript (User M)}
    (more : ∀ x, ∃ y, U' y = U x) (yes : forks U p Q k allHits 0 d) :
    forks U' p Q k allHits 0 d := by
  refine Branching.transport ?_ yes
  rintro ⟨x,i⟩ mem
  obtain ⟨y,eq⟩ := more x
  have h := sample_iff.mp mem
  refine ⟨(y,i),sample_iff.mpr ?_,?_⟩
  · simpa only [eq] using h
  intro v b
  simp only [asks,eq,imp_self]

theorem both_iff (more : ∀ i b, ∃ j, Y j false = Y i b) :
    forks (traceAt Y) p Q k allHits 0 d ↔ forks (fun j ↦ Y j false) p Q k allHits 0 d :=
  ⟨lift (fun x ↦ more x.1 x.2),lift (fun j ↦ ⟨(j,false),rfl⟩)⟩

theorem repeat_bad (run : ∀ x, Replay.RealLog Q p k (U x)) (x : I)
    (bad : obstruction p Q k (U x)) (d : Nat) : forks U p Q k true 0 d := by
  obtain ⟨i,hit,_,no⟩ := bad
  have denied : ¬ (TracePlan.required p i (U x)).leaves.OutsideWallet (U x).log k :=
    fun safe ↦ no (Cuts.full_of_cover (run x) hit ⟨safe,fun _ ↦ id,fun _ ↦ id⟩)
  rw [Labeling.wallet_iff_permitted] at denied
  push Not at denied
  obtain ⟨v,on,off⟩ := denied
  refine Branching.replicate (x,i) (sample_iff.mpr ⟨Or.inl rfl,hit⟩) ⟨v,?_⟩ d
  rintro (_|_)
  · simpa [asks] using off
  exact on

theorem no_iff (run : ∀ x, Replay.RealLog Q p k (U x)) :
    ¬ forks U p Q k true 0 d ↔
      (∀ x, ¬ obstruction p Q k (U x)) ∧ ¬ forks U p Q k false 0 d := by
  have eq (ok : ∀ x, ¬ obstruction p Q k (U x)) :
      sample U p Q k true = sample U p Q k false := by
    ext x
    simp [sample_iff,score,ok]
  constructor
  · intro no
    have ok := fun x bad ↦ no (repeat_bad run x bad d)
    refine ⟨ok,?_⟩
    rwa [forks,← eq ok]
  rintro ⟨ok,low⟩
  rwa [forks,eq ok]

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
