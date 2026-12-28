module

public import Proofs.BeeKEM.Security.SelectLevelsFoldChargeDetect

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

namespace Sampling

open Varying (height poly_height)
open Registration
open Attention (Law mass mass_mono Compares)
open RunBook.Repair (expense)

namespace Escape

open Folded
open RunBook (price history)
open RunBook.Repair (wrong)
open LeafChoice (exposed)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (B : Nat → Rules m q) (D : Nat → Source m q)
include pm pq

theorem flex_reduce (T : FlexCase P bits m q) {p : PublicEvent m}
    (yes : Scattered (flexLaw hh S T) T.d p)
    (close : Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexPair hh S T p z (clipped q z k))) :
    ∃ r, Core B D (flexLaw hh S T) T.d r ∧
      Residual.Close (totalFlex hh S T.player)
        (fun z k ↦ flexPair hh S T r z (clipped q z k)) := by
  obtain ⟨u,tiny,hard⟩ := core pm pq B D yes
  have low := flex_of_on T ((flex_compares hh S T).small.mp tiny)
  refine ⟨_,hard,close_trans close ?_⟩
  refine ((window_iff _ _).mpr low).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have eq : flexEvent hh S T p z j = flexEvent hh S T (smaller p u) z j +
      flexEvent hh S T (intersection p u) z j :=
    partition p u _ (flex_additive hh S T) z j
  simp only [magnitude,flexPair,add_sub_add_left_eq_sub]
  rw [eq,add_sub_cancel_left]

theorem raw_reduce (A : RawCase P bits m q) {p : PublicEvent m}
    (yes : Scattered (rawLaw hh S A) A.d p)
    (close : Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawPair hh S A p z (clipped q z k))) :
    ∃ r, Core B D (rawLaw hh S A) A.d r ∧
      Residual.Close (totalRaw m q h hh S A.player)
        (fun z k ↦ rawPair hh S A r z (clipped q z k)) := by
  obtain ⟨u,tiny,hard⟩ := core pm pq B D yes
  have low := raw_of_on A ((raw_compares hh S A).small.mp tiny)
  refine ⟨_,hard,close_trans close ?_⟩
  refine ((window_iff _ _).mpr low).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have eq : rawEvent hh S A p z j = rawEvent hh S A (smaller p u) z j +
      rawEvent hh S A (intersection p u) z j :=
    partition p u _ (raw_additive hh S A) z j
  simp only [magnitude,rawPair,add_sub_add_left_eq_sub]
  rw [eq,add_sub_cancel_left]

end Escape

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
