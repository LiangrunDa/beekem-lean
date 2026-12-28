module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRelativePlayers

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

namespace Relative

open Pinned (Schedule Precise selectFlex selectRaw FlexOnly RawOnly)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (sparse : ActiveSparse S)
include room sparse

theorem flex_precise (all : FlexCheck pm pq hh S) (T : FlexCase P bits m q)
    (s : Pinned.Schedule q) (a : Nat) :
    ∃ j, Precise s a (magnitude (flexEvent hh S T
      ((flexBook hh S pq T j).gap T.d (Slice.clear T.d)))) := by
  obtain ⟨b,low⟩ := all T.d s (a+1)
  let W := flexLaw hh S T
  let p := tail (a+1) b W T.d pq
  let u := screen (a+1) b W T.d pm pq
  obtain ⟨only,few⟩ := flex_spread pm pq s (a+1) b hh S T
  obtain ⟨l,upper⟩ := low (selectFlex pq s u T) rfl only few
  have near := (screen_iff (a+1) b W T.d pm pq).flex_active (hh := hh) pm pq room sparse T
  have mass := (flex_compares hh S T).down (light_small (a+1) W p q)
  refine ⟨power (a+1) b,combine (W := W) (p := p) (flexEvent hh S T)
    ?_ (from_close near.symm ⟨l,fun z hz ↦ ?_⟩) (Rules.flex_accurate T mass)⟩
  · intro v r z k eq
    simp only [flexEvent,eq]
  simpa only [Pinned.flex_rate] using upper z hz

theorem raw_precise (all : RawCheck pm pq hh S) (A : RawCase P bits m q)
    (s : Pinned.Schedule q) (a : Nat) :
    ∃ j, Precise s a (magnitude (rawEvent hh S A
      ((rawBook hh S pq A j).gap A.d (Slice.clear A.d)))) := by
  obtain ⟨b,low⟩ := all A.d s (a+1)
  let W := rawLaw hh S A
  let p := tail (a+1) b W A.d pq
  let u := screen (a+1) b W A.d pm pq
  obtain ⟨only,few⟩ := raw_spread pm pq s (a+1) b hh S A
  obtain ⟨l,upper⟩ := low (selectRaw pq s u A) rfl only few
  have near := (screen_iff (a+1) b W A.d pm pq).raw_active (hh := hh) pm pq room sparse A
  have mass := (raw_compares hh S A).down (light_small (a+1) W p q)
  refine ⟨power (a+1) b,combine (W := W) (p := p) (rawEvent hh S A)
    ?_ (from_close near.symm ⟨l,fun z hz ↦ ?_⟩) (Rules.raw_accurate A mass)⟩
  · intro v r z k eq
    simp only [rawEvent,eq]
  simpa only [Pinned.raw_rate] using upper z hz

end Relative

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
