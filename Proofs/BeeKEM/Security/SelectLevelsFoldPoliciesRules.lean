module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPoliciesRead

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

structure Rules (m q : Nat → Nat) where
  size : Nat → Nat
  poly : PolyBound size
  entry : ∀ z, Nat → Fin (size z) → Online.Adaptive.Policy (m z) (q z)
  read : ∀ z k a, Online.Adaptive.Reader (entry z k a)
  fee : ∃ u, PolyBound u ∧ ∀ z k, 1 ≤ k → ∀ a, (read z k a).Within (u z)

namespace Rules

open Varying (height poly_height)

variable (B : Rules m q) (d : Target.Selectors m q) (u : Spot.Test m q)
    (pm : PolyBound m) (pq : PolyBound q)

def covers : PublicEvent m := fun z k t ↦
  ∃ a, Covers ((B.entry z k a).atLog t) (Varying.positive q z) k (d z).2.2.1 t

def selected : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧ (u.run z k t).value = true ∧ B.covers d z k t

def directory (pm : PolyBound m) (pq : PolyBound q) : Directory m q where
  width := B.size
  poly := B.poly
  book z k := Online.Adaptive.list (B.entry z k) (Varying.positive q z) k (d z).2.2.1 (u.run z k)
  read z k := Online.Adaptive.checks (B.entry z k) (Varying.positive q z) k (d z).2.2.1 (u.run z k) (B.read z k)
  fee := by
    obtain ⟨p,pp,fee⟩ := u.cheap
    obtain ⟨r,pr,fast⟩ := B.fee
    refine ⟨_,Online.Adaptive.read_poly pm pq (poly_height pq) B.poly pp pr,?_⟩
    intro z k pos
    exact Online.Adaptive.read_steps _ _ _ _ _ _ (fee z k pos) (fast z k pos)

theorem realizes : (B.directory d u pm pq).Realizes d (B.selected d u) := by
  intro z k _ _
  exact ⟨Online.Adaptive.sound _ _ _ _ _,Online.Adaptive.unique _ _ _ _ _,fun t run ↦
    (Online.Adaptive.covered_iff (B.entry z k) (Varying.positive q z) k (d z).2.2.1 (u.run z k) t run).symm⟩

def flex (S : Setup P bits) (T : FlexCase P bits m q) :=
  (B.directory T.d u pm pq).flexTests (Varying.positive q) S T

def raw (S : Setup P bits) (A : RawCase P bits m q) :=
  (B.directory A.d u pm pq).rawTests (Varying.positive q) S A

def root (S : Setup P bits) (A : RawCase P bits m q) :=
  (B.directory A.d u pm pq).rootTests (Varying.positive q) S A

open Registration

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include room ok

theorem flex_selected (T : FlexCase P bits m q) (sparse : ActiveSparse S)
    (sec : Checks S q (B.flex u pm pq S T)) :
    WindowSmall q (flexEvent hh S T (B.selected T.d u)) :=
  (B.directory T.d u pm pq).flex_event pm pq room ok T (B.realizes T.d u pm pq) sparse sec

theorem raw_selected (A : RawCase P bits m q) (sparse : ActiveSparse S)
    (sec : Checks S q (B.raw u pm pq S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (B.root u pm pq S A)) :
    WindowSmall q (rawEvent hh S A (B.selected A.d u)) :=
  (B.directory A.d u pm pq).raw_event pm pq room ok A (B.realizes A.d u pm pq) sparse sec out

end Rules

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
