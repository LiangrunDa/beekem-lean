module

public import Proofs.BeeKEM.Security.SelectLevelsFoldVaryResult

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

abbrev Index (B : Fin l → Menu M Q c) := Σ j, Fin (B j).size

theorem count (B : Fin l → Menu M Q c) :
    Fintype.card (Index B) ≤ l*c := by
  change Fintype.card (Σ j, Fin (B j).size) ≤ l*c
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h := sum_le_sum (s := univ) (fun j _ ↦ (B j).bound)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using h

def combined (c : Nat) := c*c+c

noncomputable def pack (B : Fin l → Menu M Q c) (width : l ≤ c) : Menu M Q (combined c) where
  size := Fintype.card (Index B)
  bound := (count B).trans ((Nat.mul_le_mul_right c width).trans (Nat.le_add_right ..))
  entry a :=
    let j := (Fintype.equivFin (Index B)).symm a
    (B j.1).entry j.2
  read a :=
    let j := (Fintype.equivFin (Index B)).symm a
    (B j.1).read j.2
  fee a t len views := by
    let j := (Fintype.equivFin (Index B)).symm a
    exact ((B j.1).fee j.2 t len views).trans (Nat.le_add_left ..)

theorem inside (B : Fin l → Menu M Q c) (width : l ≤ c) (j : Fin l) (a : Fin (B j).size) :
    ∃ i, (pack B width).entry i = (B j).entry a := by
  refine ⟨Fintype.equivFin (Index B) ⟨j,a⟩,?_⟩
  exact congrArg (fun x : Index B ↦ (B x.1).entry x.2)
    ((Fintype.equivFin (Index B)).symm_apply_apply ⟨j,a⟩)

theorem supported_by_pack (width : l ≤ c) (tag : Partition M Q l)
    {t : Transcript (User M)}
    (cover : ∀ r i : Slot Q, Screen.Marked i.val (record r.val t) →
      ∃ a, Covers (((B (tag r t)).entry a).atLog (record r.val t)) p k i t) :
    (pack B width).serves p k t := by
  intro r i mark
  obtain ⟨a,hit⟩ := cover r i mark
  obtain ⟨b,eq⟩ := inside B width (tag r t) a
  exact ⟨b,by rw [eq]; exact hit⟩

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
