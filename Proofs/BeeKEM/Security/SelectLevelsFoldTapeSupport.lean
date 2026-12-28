module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTapeGame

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
variable {I : Type} [Fintype I]

variable {Y : I → Pair M} {W : Concentration.Weights (Transcript (User M))}
    {s : (Transcript (User M) → Prop) → ℝ}

theorem Exact.lift (H : Exact n Y W s) {E F : Transcript (User M) → Prop}
    (eq : mark Y E false = mark Y F false) (b : Bool) (i : I) :
    E (Y i b) ↔ F (Y i b) := by
  obtain ⟨j,hit⟩ := H.covered i b
  rw [← hit,← marked Y E false j,← marked Y F false j,eq]

theorem Exact.filter (H : Exact n Y W s) {E F : Transcript (User M) → Prop}
    (eq : mark Y E false = mark Y F false) (a : Transcript (User M) → Prop) :
    s (fun t ↦ a t ∧ E t) = s (fun t ↦ a t ∧ F t) ∧
    W.value (fun t ↦ a t ∧ E t) = W.value (fun t ↦ a t ∧ F t) := by
  have equal : mark Y (fun t ↦ a t ∧ E t) = mark Y (fun t ↦ a t ∧ F t) := by
    funext b i
    apply Bool.eq_iff_iff.mpr
    rw [marked,marked,H.lift eq b i]
  rw [H.signed,H.signed,H.mass,H.mass,equal]
  exact ⟨rfl,rfl⟩

theorem representatives {α : Type} (Y : I → Pair M)
    (E : α → Transcript (User M) → Prop) :
    ∃ L : Finset α, L.card ≤ 2 ^ Fintype.card I ∧
      ∀ d, ∃ e ∈ L, mark Y (E d) false = mark Y (E e) false := by
  classical
  let code := fun d ↦ mark Y (E d) false
  let pick := fun v : Set.range code ↦ Classical.choose v.property
  refine ⟨univ.image pick,?_,fun d ↦ ?_⟩
  · refine card_image_le.trans ?_
    rw [card_univ]
    have le := Fintype.card_subtype_le (· ∈ Set.range code)
    rwa [Fintype.card_fun,Fintype.card_bool] at le
  let v := Set.rangeFactorization code d
  exact ⟨pick v,mem_image_of_mem pick (mem_univ v),(Classical.choose_spec v.property).symm⟩

theorem Exact.plans (H : Exact n Y W s) (p : 0 < u) (Q k c : Nat) :
    ∃ L : Finset (Plan M Q c), L.card ≤ 2 ^ Fintype.card I ∧
      ∀ D : Plan M Q c, ∃ B ∈ L, ∀ a : Transcript (User M) → Prop,
        s (fun t ↦ a t ∧ D.rest p k t) = s (fun t ↦ a t ∧ B.rest p k t) ∧
        W.value (fun t ↦ a t ∧ D.rest p k t) = W.value (fun t ↦ a t ∧ B.rest p k t) := by
  obtain ⟨L,bound,rep⟩ := representatives Y (fun D : Plan M Q c ↦ D.rest p k)
  refine ⟨L,bound,fun D ↦ ?_⟩
  obtain ⟨B,mem,same⟩ := rep D
  exact ⟨B,mem,H.filter same⟩

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
