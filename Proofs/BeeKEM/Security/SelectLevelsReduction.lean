module

public import Proofs.BeeKEM.Security.SelectLevelsBatch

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

def FlexRange : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → (G z k).Covers (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T 0 z) (d z).2.2.1 (S.S z)

def RawRange : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → (G z k).Covers (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A 0 z) (d z).2.2.1 (S.S z)

theorem flex_clip (z k : Nat) :
    Derived.rate (hh z) (S.K z) (S.e z) (S.enc z) (S.decode z) (S.S z) (flexPlayer T 0 z) k =
    Derived.rate (hh z) (S.K z) (S.e z) (S.enc z) (S.decode z) (S.S z) (flexPlayer T 0 z)
      (clipped q z k) := by
  funext b
  exact congrArg (Measure.real _) (Phase.derivedEvent_cap _ _
    (fun x ↦ Actor.tagged_limit (fix T 0) z (Derived.tags x)) k b)

theorem raw_clip (z k : Nat) :
    Plain.rate (q := q z) (hh z) (S.K z) (S.e z) (S.S z) (rawPlayer q A 0 z) k =
    Plain.rate (q := q z) (hh z) (S.K z) (S.e z) (S.S z) (rawPlayer q A 0 z)
      (clipped q z k) := by
  funext b
  exact (Phase.original_capped _ (Actor.originals_limit q (fix A 0) z)).output k _ _ _

variable {G C hh S d T A}
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (pl : PolyBound L) (price : Cheap C)

include pm pq ph room ok pl price

theorem flex_program (active : FlexFast T) (before : Target.FlexBefore d T)
    (cov : FlexRange G hh S d T) (sec : Checks S q (flexMenu G C hh S d T)) :
    UniformSmall (flexKI S hh T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨keys,cipher⟩ := flex_batch pm pq ph pl ok price active sec
  rw [Phase.Private.flex_eq]
  refine scale_small (loss_poly pl pq ph d) (add_small keys cipher) ?_
  intro z k pos
  have cover := cov z _ (clipped_pos q z pos) (clipped_le q z k)
  rw [totalFlex, one_tape, Residual.flexTotal, flex_clip hh S T z k,
    flex_target (A := flexPlayer T 0 z) (G z (clipped q z k)) (Actor.tagged_limit (fix T 0) z)
      (room z) (S.fill z) (S.pad z) (S.consistent z) (d z) (before z 0) (S.enc z)
      (S.decode z) (S.parse z) (S.independent z) (S.uniformKey z) cover, Groups.flex_average]
  simp only [loss, Nat.cast_mul, Nat.cast_ofNat]
  rfl

theorem raw_program (active : RawFast q A) (before : Target.RawBefore d A)
    (cov : RawRange G hh S d A) (sec : Checks S q (rawMenu G C hh S d A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (rawRoot G C hh S d A)) :
    UniformSmall (rawKI S hh A q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨keys,cipher,output⟩ := raw_batch pm pq ph pl ok price active sec out
  rw [Phase.Private.raw_eq]
  refine scale_small (loss_poly pl pq ph d) (add_small (add_small keys cipher) output) ?_
  intro z k pos
  have cover := cov z _ (clipped_pos q z pos) (clipped_le q z k)
  rw [totalRaw, one_tape, Residual.rawTotal, raw_clip (q := q) hh S A z k,
    raw_target (A := rawPlayer q A 0 z) (S.fill z) (S.pad z) (S.consistent z) (S.independent z)
      (G z (clipped q z k)) (d z) (Actor.originals_limit q (fix A 0) z) (room z)
      (before z 0) cover, Groups.raw_average]
  simp only [loss, Nat.cast_mul, Nat.cast_ofNat]
  rfl

theorem flex_packed (active : FlexFast T) (before : Target.FlexBefore d T)
    (cov : FlexRange G hh S d T) (sec : Checks S q (flexMenu (packed G d h) C hh S d T)) :
    UniformSmall (flexKI S hh T) :=
  flex_program (G := packed G d h) (C := C) pm pq ph room ok pl price active before
    (fun z k pos small ↦ (cov z k pos small).packed) sec

theorem raw_packed (active : RawFast q A) (before : Target.RawBefore d A)
    (cov : RawRange G hh S d A) (sec : Checks S q (rawMenu (packed G d h) C hh S d A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (rawRoot (packed G d h) C hh S d A)) :
    UniformSmall (rawKI S hh A q) :=
  raw_program (G := packed G d h) (C := C) pm pq ph room ok pl price active before
    (fun z k pos small ↦ (cov z k pos small).packed) sec out

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
