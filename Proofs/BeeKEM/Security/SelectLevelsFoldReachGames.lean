module

public import Proofs.BeeKEM.Security.SelectLevelsFoldReachIff
public import Proofs.BeeKEM.Security.SelectLevelsSweepSplit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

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

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

namespace Reach

open Registration Concentration
open Attention (Law mass mass_mono Compares)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Attention (SlowClose slowClose)

variable (sparse : ActiveSparse S)

section
variable (T : FlexCase P bits m q)

noncomputable def flexBook (hh : ∀ z, 0 < h z) (S : Setup P bits) (pq : PolyBound q)
    (T : FlexCase P bits m q) :=
  choose (flexLaw hh S T) T.d pq

include pq in
theorem flex_visible : Visible bits T.d (flexMass hh S T) ↔
    ∃ R, Rules.Approx bits T.d (flexMass hh S T) R :=
  visible_iff_approx (flex_compares hh S T) pq

variable (sec : ∀ b, Checks S q ((flexBook hh S pq T b).flex (Spot.always m q) pm pq S T))
include room ok sparse sec

theorem flex_slow : SlowClose q (totalFlex hh S T.player)
    (fun R ↦ flexPair hh S T (rest (flexLaw hh S T) T.d pq R)) :=
  slowClose (fun b ↦ (flexBook hh S pq T b).flex_gap pm pq room ok sparse T (sec b))
    (fun _ _ _ ↦ rfl)

theorem flex_decompose : ∃ p, Isolated bits T.d (flexMass hh S T) p ∧
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexPair hh S T p z (clipped q z k)) := by
  obtain ⟨R,grow,close⟩ := (flex_slow pm pq room ok sparse T sec).some
  exact ⟨_,(isolated_iff (flex_compares hh S T) pq).mpr
    (diffuse_rest _ _ pq grow.2.2),close⟩

end

section
variable (A : RawCase P bits m q)

noncomputable def rawBook (hh : ∀ z, 0 < h z) (S : Setup P bits) (pq : PolyBound q)
    (A : RawCase P bits m q) :=
  choose (rawLaw hh S A) A.d pq

include pq in
theorem raw_visible : Visible bits A.d (rawMass hh S A) ↔
    ∃ R, Rules.Approx bits A.d (rawMass hh S A) R :=
  visible_iff_approx (raw_compares hh S A) pq

variable (sec : ∀ b, Checks S q ((rawBook hh S pq A b).raw (Spot.always m q) pm pq S A))
    (out : ∀ b, RandomBits.Unary.Root S.S S.T q S.e
      ((rawBook hh S pq A b).root (Spot.always m q) pm pq S A))
include room ok sparse sec out

theorem raw_slow : SlowClose q (totalRaw m q h hh S A.player)
    (fun R ↦ rawPair hh S A (rest (rawLaw hh S A) A.d pq R)) :=
  slowClose (fun b ↦ (rawBook hh S pq A b).raw_gap pm pq room ok sparse A (sec b) (out b))
    (fun _ _ _ ↦ rfl)

theorem raw_decompose : ∃ p, Isolated bits A.d (rawMass hh S A) p ∧
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawPair hh S A p z (clipped q z k)) := by
  obtain ⟨R,grow,close⟩ := (raw_slow pm pq room ok sparse A sec out).some
  exact ⟨_,(isolated_iff (raw_compares hh S A) pq).mpr
    (diffuse_rest _ _ pq grow.2.2),close⟩

end

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
