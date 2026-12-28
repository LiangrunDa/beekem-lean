module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleMass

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

namespace ByPrefix

open Registration
open Adaptive.Learning (Scheme)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

section
variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (B : Rules m q) (L : Nat → Nat) (T : FlexCase P bits m q) (A : RawCase P bits m q)
    (pm : PolyBound m) (pq : PolyBound q)

def FlexOK := (Study.flex S T).Frequent hh S B (Slice.clear T.d) L
def RawOK := (Study.raw A).Frequent hh S B (Slice.clear A.d) L

noncomputable def flexRules (pl : PolyBound L) :=
  (Study.flex S T).rules B (Slice.clear T.d) pm pq pl hh S

noncomputable def rawRules (pl : PolyBound L) :=
  (Study.raw A).rules B (Slice.clear A.d) pm pq pl hh S

end

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (sparse : ActiveSparse S) (B : Rules m q)

include room ok sparse

section
variable (T : FlexCase P bits m q) (freq : FlexOK hh S B L T)
    (sec : Checks S q ((flexRules hh S B L T pm pq pl).flex (Spot.always m q) pm pq S T))
include freq sec

theorem flex_close : Residual.Close (totalFlex hh S T.player)
    (fun z k ↦ flexEvent hh S T (overdue T.d) z (clipped q z k)) := by
  have low := flex_of_on T (flex_small pm pq pl room sparse B (Slice.clear T.d) T freq)
  exact close_trans (Slice.flex_partial pm pq room ok sparse T (Slice.full_on _ T.d) low sec)
    ((Slice.rest_clear T.d).flex_active pm pq room sparse T)

theorem flex_iff :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,(flex_close pm pq pl room ok sparse B T freq sec).iff_small,window_iff]

end

section
variable (A : RawCase P bits m q) (freq : RawOK hh S B L A)
    (sec : Checks S q ((rawRules hh S B L A pm pq pl).raw (Spot.always m q) pm pq S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      ((rawRules hh S B L A pm pq pl).root (Spot.always m q) pm pq S A))
include freq sec out

theorem raw_close : Residual.Close (totalRaw m q h hh S A.player)
    (fun z k ↦ rawEvent hh S A (overdue A.d) z (clipped q z k)) := by
  have low := raw_of_on A (raw_small pm pq pl room sparse B (Slice.clear A.d) A freq)
  exact close_trans (Slice.raw_partial pm pq room ok sparse A (Slice.full_on _ A.d) low sec out)
    ((Slice.rest_clear A.d).raw_active pm pq room sparse A)

theorem raw_iff :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,(raw_close pm pq pl room ok sparse B A freq sec out).iff_small,window_iff]

end

end ByPrefix

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
