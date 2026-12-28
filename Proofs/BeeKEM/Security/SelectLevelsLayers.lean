module

public import Proofs.BeeKEM.Security.SelectLevelsBracket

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (ph : PolyBound h) (small : Negligible S.honestError)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

include pm pq room ok

section
variable (secure : ∀ R, Paper.Menu.Core S q reveal
    (flexWallet (.cuts pm pq R) (Varying.positive q) S))
include secure

theorem flex_tails :
    TailClose q (totalFlex hh S T.player) (flexTail hh S T) := by
  intro r
  cases r with
  | zero =>
    rw [flex_tail_zero hh S T]
    exact close_self _
  | succ r =>
    rw [flex_tail_succ]
    exact flex_pending_close pm pq room ok r (secure r) T

theorem flex_layer_small (r : Nat) : WindowSmall q (flexLayer hh S T r) :=
  (flex_tails pm pq room ok T secure).single (flex_layer hh S T) r

theorem flex_growth :
    ∃ R, Growing R ∧ TailClose.Control q (totalFlex hh S T.player)
      (flexTail hh S T) (flexLayer hh S T) R :=
  (flex_tails pm pq room ok T secure).growth (flex_layer hh S T)

include ph small in
theorem flex_bracket :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q, Bracket q (fun R ↦ flexPending R hh S T) := by
  rw [flex_pending pm pq room ok ph small 0 (secure 0)]
  refine forall_congr' fun T ↦ ?_
  have all : TailClose q (totalFlex hh S T.player) (fun R ↦ flexPending R hh S T) :=
    fun R ↦ flex_pending_close pm pq room ok R (secure R) T
  exact (all.tail_iff 0).symm.trans all.bracket_iff

end

section
variable (secure : ∀ R, Paper.Menu.Core S q reveal
    (rawWallet (.cuts pm pq R) (Varying.positive q) S))
    (extra : ∀ R A, RandomBits.Unary.Root S.S S.T q S.e
      (walletRoot (.cuts pm pq R) (Varying.positive q) S A))
include secure extra

theorem raw_tails :
    TailClose q (totalRaw m q h hh S A.player) (rawTail hh S A) := by
  intro r
  cases r with
  | zero =>
    rw [raw_tail_zero hh S A]
    exact close_self _
  | succ r =>
    rw [raw_tail_succ]
    exact raw_pending_close pm pq room ok r (secure r) (extra r) A

theorem raw_layer_small (r : Nat) : WindowSmall q (rawLayer hh S A r) :=
  (raw_tails pm pq room ok A secure extra).single (raw_layer hh S A) r

theorem raw_growth :
    ∃ R, Growing R ∧ TailClose.Control q (totalRaw m q h hh S A.player)
      (rawTail hh S A) (rawLayer hh S A) R :=
  (raw_tails pm pq room ok A secure extra).growth (raw_layer hh S A)

include ph small in
theorem raw_bracket :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q, Bracket q (fun R ↦ rawPending R hh S A) := by
  rw [raw_pending pm pq room ok ph small 0 (secure 0) (extra 0)]
  refine forall_congr' fun A ↦ ?_
  have all : TailClose q (totalRaw m q h hh S A.player) (fun R ↦ rawPending R hh S A) :=
    fun R ↦ raw_pending_close pm pq room ok R (secure R) (extra R) A
  exact (all.tail_iff 0).symm.trans all.bracket_iff

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
