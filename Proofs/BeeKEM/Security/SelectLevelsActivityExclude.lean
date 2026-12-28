module

public import Proofs.BeeKEM.Security.SelectLevelsActivitySelect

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

include pm pq room ok

open Attention (Isolated)

theorem flex_exclude (T : FlexCase P bits m q) (I : Nat → PublicEvent m)
    (common : ∀ a, Admission.Common T.d (I a)) (sparse : ActiveSparse S)
    (tests : ∀ b, Checks S q (flexGreedy pq hh S T b)) :
    ∃ (U : Nat → Nat) (p : PublicEvent m), Growing U ∧
      Isolated bits T.d (flexMass hh S T) p ∧ Exclusion.restricts T.d I U p ∧
      Residual.Close (totalFlex hh S T.player)
        (fun z k ↦ flexPair hh S T p z (clipped q z k)) := by
  obtain ⟨p,iso,close⟩ := flex_decompose pm pq room ok T sparse tests
  have eq := (flex_compares hh S T).isolated (d := T.d) (p := p) pm pq
  obtain ⟨U,r,rise,thin,yes,bound⟩ := Exclusion.select pm pq (eq.mpr iso) common
    (flex_dominated hh S T) (fun z k ↦ flexEvent hh S T (overdue T.d) z (clipped q z k))
  exact ⟨U,r,rise,((flex_compares hh S T).isolated pm pq).mp thin,yes,close_trans close bound⟩

theorem raw_exclude (A : RawCase P bits m q) (I : Nat → PublicEvent m)
    (common : ∀ a, Admission.Common A.d (I a)) (sparse : ActiveSparse S)
    (tests : ∀ b, Checks S q (rawGreedy pq hh S A b))
    (extra : ∀ b, RandomBits.Unary.Root S.S S.T q S.e (greedyRoot pq hh S A b)) :
    ∃ (U : Nat → Nat) (p : PublicEvent m), Growing U ∧
      Isolated bits A.d (rawMass hh S A) p ∧ Exclusion.restricts A.d I U p ∧
      Residual.Close (totalRaw m q h hh S A.player)
        (fun z k ↦ rawPair hh S A p z (clipped q z k)) := by
  obtain ⟨p,iso,close⟩ := raw_decompose pm pq room ok A sparse tests extra
  have eq := (raw_compares hh S A).isolated (d := A.d) (p := p) pm pq
  obtain ⟨U,r,rise,thin,yes,bound⟩ := Exclusion.select pm pq (eq.mpr iso) common
    (raw_dominated hh S A) (fun z k ↦ rawEvent hh S A (overdue A.d) z (clipped q z k))
  exact ⟨U,r,rise,((raw_compares hh S A).isolated pm pq).mp thin,yes,close_trans close bound⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
