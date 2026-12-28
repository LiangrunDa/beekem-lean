module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPoliciesMiss
public import Proofs.BeeKEM.Security.SelectLevelsRegistrationTransfer
public import Proofs.BeeKEM.Security.SelectLevelsFocusTransfer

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

namespace Rules

open Varying (height poly_height)
open Registration

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (B : Rules m q) (d : Target.Selectors m q) {p : PublicEvent m}
    (sparse : ActiveSparse S)

def Adequate (p : PublicEvent m) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t, Replay.RealLog (q z) (Varying.positive q z) k t →
    Screen.Accept k (d z).2.2.1.val t → p z k t → B.covers d z k t

theorem excludes (yes : B.Adequate d p) : RealSub q (B.missed d) (exceptFor p) :=
  fun z k pos le t run miss hit ↦ miss.2 (yes z k pos le t run miss.1 hit)

include room ok sparse

section
variable (T : FlexCase P bits m q)
    (sec : Checks S q (B.flex (Spot.always m q) pm pq S T))
include sec

theorem flex_residual (same : RealIff q (B.missed T.d) p) :
    Residual.Close (totalFlex hh S T.player) (fun z k ↦ flexEvent hh S T p z (clipped q z k)) :=
  close_trans (B.flex_close pm pq room ok T sparse sec) (same.flex_active pm pq room sparse T)

theorem flex_enough (yes : B.Adequate T.d p)
    (small : SmallOn bits (flexMass hh S T (exceptFor p))) :
    UniformSmall (flexKI S hh T.player) :=
  (B.flex_iff pm pq room ok T sparse sec).mpr
    (flex_of_on T ((B.excludes T.d yes).flex_on pm pq room sparse T small))

theorem flex_supported (yes : B.Adequate T.d p) (all : flexSupports hh S T p) :
    UniformSmall (flexKI S hh T.player) :=
  B.flex_enough pm pq room ok sparse T sec yes (small_on (flex_mass_zero hh S T all))

end

section
variable (A : RawCase P bits m q)
    (sec : Checks S q (B.raw (Spot.always m q) pm pq S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (B.root (Spot.always m q) pm pq S A))
include sec out

theorem raw_residual (same : RealIff q (B.missed A.d) p) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A p z (clipped q z k)) :=
  close_trans (B.raw_close pm pq room ok A sparse sec out) (same.raw_active pm pq room sparse A)

theorem raw_enough (yes : B.Adequate A.d p)
    (small : SmallOn bits (rawMass hh S A (exceptFor p))) :
    UniformSmall (rawKI S hh A.player q) :=
  (B.raw_iff pm pq room ok A sparse sec out).mpr
    (raw_of_on A ((B.excludes A.d yes).raw_on pm pq room sparse A small))

theorem raw_supported (yes : B.Adequate A.d p) (all : rawSupports hh S A p) :
    UniformSmall (rawKI S hh A.player q) :=
  B.raw_enough pm pq room ok sparse A sec out yes (small_on (raw_mass_zero hh S A all))

end

end Rules

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
