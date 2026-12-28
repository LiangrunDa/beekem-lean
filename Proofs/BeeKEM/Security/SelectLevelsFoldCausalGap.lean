module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSamplePass
public import Proofs.BeeKEM.Security.SelectLevelsFoldHigh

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

open Registration

namespace Rules

variable (B : Rules m q) (d : Target.Selectors m q)

def gap (p : PublicEvent m) : PublicEvent m := fun z k t ↦
  relevant d p z k t ∧ ¬ B.covers d z k t

def pending : PublicEvent m := fun z k t ↦
  overdue d z k t ∨ B.gap d (Slice.clear d) z k t

theorem decomposition : RealIff q (B.missed d) (B.pending d) := by
  intro z k pos le t run
  constructor
  · rintro ⟨hit,no⟩
    by_cases bad : overdue d z k t
    · exact Or.inl bad
    exact Or.inr ⟨⟨pos,le,run,bad,hit⟩,no⟩
  rintro (bad | ⟨⟨_,_,_,_,hit⟩,no⟩)
  · have hit := ((Folded.Threshold.overdue_iff d pos run).mp bad).1
    exact ⟨hit,fun cover ↦ ((Slice.full_on B d z k pos le t run hit cover).mp rfl) bad⟩
  exact ⟨hit,no⟩

theorem separate_gap (z k t) (yes : B.gap d (Slice.clear d) z k t) :
    ¬ overdue d z k t := yes.1.2.2.2.1

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (sparse : ActiveSparse S)

section
variable (T : FlexCase P bits m q)

theorem flex_pending (z k : Nat) :
    flexEvent hh S T (B.pending T.d) z k = flexPair hh S T (B.gap T.d (Slice.clear T.d)) z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (S.S z)
    _ _ (B.separate_gap T.d z k)

include room ok sparse in
theorem flex_gap (sec : Checks S q (B.flex (Spot.always m q) pm pq S T)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexPair hh S T (B.gap T.d (Slice.clear T.d)) z (clipped q z k)) := by
  simp only [← B.flex_pending T]
  exact close_trans (B.flex_close pm pq room ok T sparse sec)
    ((B.decomposition T.d).flex_active pm pq room sparse T)

end

section
variable (A : RawCase P bits m q)

theorem raw_pending (z k : Nat) :
    rawEvent hh S A (B.pending A.d) z k = rawPair hh S A (B.gap A.d (Slice.clear A.d)) z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) _ _ (B.separate_gap A.d z k)

include room ok sparse in
theorem raw_gap (sec : Checks S q (B.raw (Spot.always m q) pm pq S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (B.root (Spot.always m q) pm pq S A)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawPair hh S A (B.gap A.d (Slice.clear A.d)) z (clipped q z k)) := by
  simp only [← B.raw_pending A]
  exact close_trans (B.raw_close pm pq room ok A sparse sec out)
    ((B.decomposition A.d).raw_active pm pq room sparse A)

end

end Rules

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
