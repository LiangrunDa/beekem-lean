module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixFamily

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

namespace ByPrefix.FiniteTest

section

variable {B : Rules m q} {p : PublicEvent m} {d : Target.Selectors m q}
    (H : FiniteTest B d p L) (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)

noncomputable def rules : Rules m q :=
  ((finite_iff B d p pm pq pl).mp H).choose.rules d pm pq pl

theorem adequate : (H.rules pm pq pl).Adequate d p :=
  ((finite_iff B d p pm pq pl).mp H).choose_spec

end

open Registration

variable {B : Rules m q} {p : PublicEvent m}
    (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include room ok

section
variable (T : FlexCase P bits m q) (H : FiniteTest B T.d p L)
    (secure : WithRegistration S q reveal
      (fun _ : Unit ↦ (H.rules pm pq pl).flex (Spot.always m q) pm pq S T))
include secure

theorem flex_enough (small : SmallOn bits (flexMass hh S T (exceptFor p))) :
    UniformSmall (flexKI S hh T.player) := by
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits secure
  exact (H.rules pm pq pl).flex_enough pm pq room ok sparse T (tests ())
    (H.adequate pm pq pl) small

theorem flex (all : flexSupports hh S T p) : UniformSmall (flexKI S hh T.player) :=
  H.flex_enough pm pq pl room ok T secure (small_on (flex_mass_zero hh S T all))

end

section
variable (A : RawCase P bits m q) (H : FiniteTest B A.d p L)
    (secure : WithRegistration S q reveal
      (fun _ : Unit ↦ (H.rules pm pq pl).raw (Spot.always m q) pm pq S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      ((H.rules pm pq pl).root (Spot.always m q) pm pq S A))
include secure out

theorem raw_enough (small : SmallOn bits (rawMass hh S A (exceptFor p))) :
    UniformSmall (rawKI S hh A.player q) := by
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits secure
  exact (H.rules pm pq pl).raw_enough pm pq room ok sparse A (tests ()) out
    (H.adequate pm pq pl) small

theorem raw (all : rawSupports hh S A p) : UniformSmall (rawKI S hh A.player q) :=
  H.raw_enough pm pq pl room ok A secure out (small_on (raw_mass_zero hh S A all))

end

end ByPrefix.FiniteTest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
