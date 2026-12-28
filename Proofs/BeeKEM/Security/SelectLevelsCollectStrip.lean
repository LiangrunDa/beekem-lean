module

public import Proofs.BeeKEM.Security.SelectLevelsCollectFast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace Stored

open Lottery.Retry (mean)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {r : Nat → Nat} (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (c : Distinct.Rank q)

noncomputable def flexBase (T : Tagged P bits m q σ r) : Amount :=
  fun z k ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    diff (Derived.rate (hh z) (S.K z) (S.e z) (S.enc z) (S.decode z) (S.S z)
      (fun ids ↦ Collect.player (S.fill z) ((c z).val+1) (flexPlayer T i.val z ids)) k)

noncomputable def rawBase (A : Phase.Private.Original P bits m σ r) : Amount :=
  fun z k ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    diff (Plain.rate (q := q z) (hh z) (S.K z) (S.e z) (S.S z)
      (Collect.player (S.fill z) ((c z).val+1) (rawPlayer q A i.val z)) k)

variable {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

theorem flex_strip
    (good : ∀ z i ids, Collect.Respects ((c z).val+1) (flexPlayer T i z ids)) (z k : Nat) :
    flexBase hh S c T z k = totalFlex hh S T z k := by
  unfold totalFlex Phase.Randomize.avg flexBase
  apply congrArg mean
  funext i
  dsimp only
  rw [Residual.flexTotal]
  have eq ids := good z i.val ids (S.fill z)
  simp only [eq]

theorem raw_strip
    (good : ∀ z i, Collect.Respects ((c z).val+1) (rawPlayer q A i z)) (z k : Nat) :
    rawBase hh S c A z k = totalRaw m q h hh S A z k := by
  unfold totalRaw Phase.Randomize.avg rawBase
  apply congrArg mean
  funext i
  dsimp only
  rw [Residual.rawTotal]
  rw [good z i.val (S.fill z)]

end Stored

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
