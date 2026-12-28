module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRoutePlayers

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

namespace RouteMenu

open Levels.Assignment
open Levels.RunBook.Repair (expense)
open Varying (height poly_height)
open Registration
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

structure Plan (m q : Nat → Nat) where
  base : Family.Policies.Rules m q
  prior : Prior base
  budget : Nat
  scale : Nat → Nat
  poly : PolyBound scale

namespace Plan

variable (C : Plan m q)

noncomputable def menu := rules pm pq C.poly C.base C.prior C.budget

def residual (d : Target.Selectors m q) := rest C.base C.prior C.budget d C.scale

theorem same (d : Target.Selectors m q) :
    RealIff q ((C.menu pm pq).gap d (Family.Policies.Slice.clear d)) (C.residual d) :=
  gap_iff pm pq C.poly C.base C.prior C.budget d

end Plan

include pm pq room ok

theorem flex_balanced {B : Family.Policies.Rules m q} (pos : ∀ z, 0 < B.size z)
    (pl : PolyBound L) (R : Nat) (T : FlexCase P bits m q) (secure : WithRegistration S q reveal
      (fun _ : Unit ↦ (rules pm pq pl B (independent B pos) R).flex (Spot.always m q) pm pq S T))
    (small : SmallOn bits (flexMass hh S T (exceptFor (balanced B R T.d L)))) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_late pm pq room ok pl B _ R T secure (unbalanced B R T.d pos) small

theorem raw_balanced {B : Family.Policies.Rules m q} (pos : ∀ z, 0 < B.size z)
    (pl : PolyBound L) (R : Nat) (A : RawCase P bits m q) (secure : WithRegistration S q reveal
      (fun _ : Unit ↦ (rules pm pq pl B (independent B pos) R).raw (Spot.always m q) pm pq S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      ((rules pm pq pl B (independent B pos) R).root (Spot.always m q) pm pq S A))
    (small : SmallOn bits (rawMass hh S A (exceptFor (balanced B R A.d L)))) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_late pm pq room ok pl B _ R A secure out (unbalanced B R A.d pos) small

variable (ph : PolyBound h) (small : Negligible S.honestError)
include ph small

theorem flex_all (C : FlexCase P bits m q → Plan m q)
    (secure : WithRegistration S q reveal
      (fun T ↦ ((C T).menu pm pq).flex (Spot.always m q) pm pq S T)) :
    FlexAll hh S m q ↔ ∀ T, RosterCases.four T.d (flexScore hh S T) ∧
      WindowSmall q (flexEvent hh S T ((C T).residual T.d)) :=
  RunMenu.flex_criterion pm pq room ok ph small (fun T ↦ (C T).menu pm pq)
    (fun T ↦ (C T).residual T.d) secure (fun T ↦ (C T).same pm pq T.d)

theorem raw_all (C : RawCase P bits m q → Plan m q)
    (secure : WithRegistration S q reveal
      (fun A ↦ ((C A).menu pm pq).raw (Spot.always m q) pm pq S A))
    (out : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (((C A).menu pm pq).root (Spot.always m q) pm pq S A)) :
    RawAll hh S m q ↔ ∀ A, RosterCases.four A.d (rawScore hh S A) ∧
      WindowSmall q (rawEvent hh S A ((C A).residual A.d)) :=
  RunMenu.raw_criterion pm pq room ok ph small (fun A ↦ (C A).menu pm pq)
    (fun A ↦ (C A).residual A.d) secure out (fun A ↦ (C A).same pm pq A.d)

end RouteMenu

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
