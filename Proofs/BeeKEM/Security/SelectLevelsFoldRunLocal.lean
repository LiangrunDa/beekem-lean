module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRunPlayers

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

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

namespace RunMenu

open Levels.RunBook
open Varying (height poly_height)
open Registration
open Levels.Online.Adaptive.Ordinal (Chart)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open TracePlan (LocalPeers InitialClear)

variable (R : Nat)

def localSafe (d : Target.Selectors m q) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → LocalPeers i t ∧ InitialClear k i t ∧
    (LeafChoice.exposed t).card ≤ R

theorem local_safe (d : Target.Selectors m q) : (rules pm pq R).Adequate d (localSafe R d) := by
  intro z k pos _ t run hit yes
  obtain ⟨vis,safe⟩ := yes hit
  exact (local_iff pm pq R d run hit pos vis).mpr safe

include pm pq room ok

theorem flex_safe (T : FlexCase P bits m q) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ (rules pm pq R).flex (Spot.always m q) pm pq S T))
    (all : flexSupports hh S T (localSafe R T.d)) : UniformSmall (flexKI S hh T.player) := by
  obtain ⟨sparse,checks⟩ := Threshold.checked ok.bits secure
  exact (rules pm pq R).flex_supported pm pq room ok sparse T (checks ())
    (local_safe pm pq R T.d) all

theorem raw_safe (A : RawCase P bits m q) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ (rules pm pq R).raw (Spot.always m q) pm pq S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      ((rules pm pq R).root (Spot.always m q) pm pq S A))
    (all : rawSupports hh S A (localSafe R A.d)) : UniformSmall (rawKI S hh A.player q) := by
  obtain ⟨sparse,checks⟩ := Threshold.checked ok.bits secure
  exact (rules pm pq R).raw_supported pm pq room ok sparse A (checks ()) out
    (local_safe pm pq R A.d) all

end RunMenu

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
