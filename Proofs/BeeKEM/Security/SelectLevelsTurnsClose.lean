module

public import Proofs.BeeKEM.Security.SelectLevelsTurnsPlayer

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

open Registration

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)

include pm pq room

open Attention (Isolated)
open TurnEvents (rejected pending)

theorem flex_turn_close (sparse : ActiveSparse S) (T : FlexCase P bits m q) {p : PublicEvent m}
    (iso : Isolated bits T.d (flexMass hh S T) p) :
    Residual.Close (fun z k ↦ flexPair hh S T p z (clipped q z k))
      (fun z k ↦ flexEvent hh S T (pending T.d p) z (clipped q z k)) := by
  have diff := (TurnEvents.same T.d).flex_active (hh := hh) pm pq room sparse T
  have step (z k : Nat) : flexEvent hh S T (pending T.d p) z k =
      flexEvent hh S T (rejected T.d) z k + flexEvent hh S T p z k :=
    (flex_additive hh S T z k).2 (rejected T.d z k) (p z k)
      (fun t mem ↦ TurnEvents.exclusive (iso.1 z k t mem))
  refine diff.mono fun z k _ ↦ ?_
  simp only [magnitude,step,flexPair,add_sub_add_right_eq_sub,le_refl]

theorem raw_turn_close (sparse : ActiveSparse S) (A : RawCase P bits m q) {p : PublicEvent m}
    (iso : Isolated bits A.d (rawMass hh S A) p) :
    Residual.Close (fun z k ↦ rawPair hh S A p z (clipped q z k))
      (fun z k ↦ rawEvent hh S A (pending A.d p) z (clipped q z k)) := by
  have diff := (TurnEvents.same A.d).raw_active (hh := hh) pm pq room sparse A
  have step (z k : Nat) : rawEvent hh S A (pending A.d p) z k =
      rawEvent hh S A (rejected A.d) z k + rawEvent hh S A p z k :=
    (raw_additive hh S A z k).2 (rejected A.d z k) (p z k)
      (fun t mem ↦ TurnEvents.exclusive (iso.1 z k t mem))
  refine diff.mono fun z k _ ↦ ?_
  simp only [magnitude,step,rawPair,add_sub_add_right_eq_sub,le_refl]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
