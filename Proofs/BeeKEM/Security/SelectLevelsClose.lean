module

public import Proofs.BeeKEM.Security.SelectLevelsRemainder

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
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Wide.Select.Meter (Classifier)
open Phase.Learning.Meter (Generator)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (G : Plans m q L) (C : Classifiers G) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (d : Target.Selectors m q) (T : Phase.Private.Tagged P bits m q σ (fun _ ↦ 0))
    (A : Phase.Private.Original P bits m σ (fun _ ↦ 0))

def Deep (G : Plans m q L) (h : Nat → Nat) (d : Target.Selectors m q) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ r, h z ≤ ((G z k).profile r).keep (d z).2.2.1

noncomputable def flexMiss : Amount := fun z k ↦
  let l := clipped q z k
  diff ((G z l).missedRate (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) l (flexPlayer T 0 z) (d z).2.2.1 (S.S z))

noncomputable def rawMiss : Amount := fun z k ↦
  let l := clipped q z k
  diff ((G z l).missedRate (hh z) (S.K z) (S.e z)
    Data.unchanged l (fun _ ↦ rawPlayer q A 0 z) (d z).2.2.1 (S.S z))

variable {G C hh S d T A}
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (pl : PolyBound L) (price : Cheap C)

include pm pq ph room ok pl price

variable (deep : Deep G h d)
include deep

theorem flex_close (active : FlexFast T) (before : Target.FlexBefore d T)
    (sec : Checks S q (flexMenu G C hh S d T)) :
    Residual.Close (totalFlex hh S T) (flexMiss G hh S d T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨keys,cipher⟩ := flex_batch pm pq ph pl ok price active sec
  refine scale_small (loss_poly pl pq ph d) (add_small keys cipher) ?_
  intro z k pos
  have ht := deep z _ (clipped_pos q z pos) (clipped_le q z k)
  rw [totalFlex, one_tape, Residual.flexTotal, flex_clip hh S T z k,
    Groups.flex_missing (A := flexPlayer T 0 z) (G z (clipped q z k))
      (Actor.tagged_limit (fix T 0) z) (room z) (S.fill z) (S.pad z)
      (S.consistent z) (d z) (before z 0) (S.enc z) (S.decode z)
      (S.independent z) ht (S.parse z) (S.uniformKey z), flexMiss, add_sub_cancel_right,
    Groups.flex_average]
  simp only [loss, Nat.cast_mul, Nat.cast_ofNat]
  rfl

theorem raw_close (active : RawFast q A) (before : Target.RawBefore d A)
    (sec : Checks S q (rawMenu G C hh S d A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (rawRoot G C hh S d A)) :
    Residual.Close (totalRaw m q h hh S A) (rawMiss G hh S d A) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨keys,cipher,output⟩ := raw_batch pm pq ph pl ok price active sec out
  refine scale_small (loss_poly pl pq ph d) (add_small (add_small keys cipher) output) ?_
  intro z k pos
  have ht := deep z _ (clipped_pos q z pos) (clipped_le q z k)
  rw [totalRaw, one_tape, Residual.rawTotal, raw_clip (q := q) hh S A z k,
    Groups.raw_missing (B := rawPlayer q A 0 z) (G z (clipped q z k)) (room z)
      (S.fill z) (S.pad z) (S.consistent z) (d z) (S.independent z) ht
      (Actor.originals_limit q (fix A 0) z) (before z 0), rawMiss, add_sub_cancel_right,
    Groups.raw_average]
  simp only [loss, Nat.cast_mul, Nat.cast_ofNat]
  rfl

theorem flex_iff (active : FlexFast T) (before : Target.FlexBefore d T)
    (sec : Checks S q (flexMenu G C hh S d T)) :
    UniformSmall (flexKI S hh T) ↔ UniformSmall (magnitude (flexMiss G hh S d T)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  exact (flex_close pm pq ph room ok pl price deep active before sec).iff_small

theorem raw_iff (active : RawFast q A) (before : Target.RawBefore d A)
    (sec : Checks S q (rawMenu G C hh S d A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (rawRoot G C hh S d A)) :
    UniformSmall (rawKI S hh A q) ↔ UniformSmall (magnitude (rawMiss G hh S d A)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  exact (raw_close pm pq ph room ok pl price deep active before sec out).iff_small

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
