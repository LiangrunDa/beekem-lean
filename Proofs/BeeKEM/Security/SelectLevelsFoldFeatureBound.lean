module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFeatures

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

namespace Features

variable (F : Features m q N) (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (d : Target.Selectors m q)

open Registration

theorem sub_adequate {p : PublicEvent m} (sub : RealSub q p (F.fits d L)) :
    (F.rules pm pq pl d).Adequate d p :=
  fun z k pos le t run hit yes ↦ F.adequate pm pq pl d z k pos le t run hit
    (sub z k pos le t run yes)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {p : PublicEvent m} (r a : Nat)
include room ok

section
variable (T : FlexCase P bits m q)

theorem flex_enough (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ F.flex pm pq pl S T)) (sub : RealSub q p (F.fits T.d L))
    (small : SmallOn bits (flexMass hh S T (exceptFor p))) :
    UniformSmall (flexKI S hh T.player) := by
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits secure
  exact (F.rules pm pq pl T.d).flex_enough pm pq room ok sparse T (tests ())
    (F.sub_adequate pm pq pl T.d sub) small

theorem flex_supported (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ F.flex pm pq pl S T)) (sub : RealSub q p (F.fits T.d L))
    (all : flexSupports hh S T p) : UniformSmall (flexKI S hh T.player) :=
  F.flex_enough pm pq pl room ok T secure sub (small_on (flex_mass_zero hh S T all))

theorem flex_small (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ F.flex pm pq (Folded.Threshold.poly F.poly r a) S T))
    (all : flexSupports hh S T (F.small T.d r a)) :
    UniformSmall (flexKI S hh T.player) :=
  F.flex_supported pm pq _ room ok T secure (F.small_sub T.d r a) all

end

section
variable (A : RawCase P bits m q)

theorem raw_enough (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ F.raw pm pq pl S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (F.root pm pq pl S A))
    (sub : RealSub q p (F.fits A.d L)) (small : SmallOn bits (rawMass hh S A (exceptFor p))) :
    UniformSmall (rawKI S hh A.player q) := by
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits secure
  exact (F.rules pm pq pl A.d).raw_enough pm pq room ok sparse A (tests ()) out
    (F.sub_adequate pm pq pl A.d sub) small

theorem raw_supported (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ F.raw pm pq pl S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (F.root pm pq pl S A))
    (sub : RealSub q p (F.fits A.d L))
    (all : rawSupports hh S A p) : UniformSmall (rawKI S hh A.player q) :=
  F.raw_enough pm pq pl room ok A secure out sub (small_on (raw_mass_zero hh S A all))

theorem raw_small (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ F.raw pm pq (Folded.Threshold.poly F.poly r a) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (F.root pm pq (Folded.Threshold.poly F.poly r a) S A))
    (all : rawSupports hh S A (F.small A.d r a)) :
    UniformSmall (rawKI S hh A.player q) :=
  F.raw_supported pm pq _ room ok A secure out (F.small_sub A.d r a) all

end

end Features

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
