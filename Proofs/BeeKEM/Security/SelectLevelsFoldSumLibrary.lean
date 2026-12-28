module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSumIsolated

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

structure Library (m q : Nat → Nat) where
  count : Nat → Nat → Nat
  row : ∀ z k, Fin (count z k) → Online.Adaptive.Policy (m z) (q z)
  read : ∀ z k a, Online.Adaptive.Reader (row z k a)
  fee : ∃ u, PolyBound u ∧ ∀ z k, 1 ≤ k → ∀ a, (read z k a).Within (u z)

namespace Library

variable (B : Library m q)

abbrev Prior := ∀ z k, Assignment.Pool (m z) (B.count z k)

def uniform (pos : ∀ z k, 0 < B.count z k) : B.Prior :=
  fun z k ↦ Assignment.Pool.uniform _ _ (pos z k)

def pool (pm : PolyBound m) (pq : PolyBound q) (D : B.Prior) : Source m q where
  samples z k := (D z k).samples
  finite z k := (D z k).finite
  live z k := (D z k).live
  item z k a := ⟨Assignment.mix (B.row z k) ((D z k).draw a),
    Assignment.reader (B.read z k) ((D z k).draw a)⟩
  fee := by
    obtain ⟨u,pu,fast⟩ := B.fee
    exact ⟨_,Assignment.fee_poly pm pq pu,fun z k pos _ ↦
      Assignment.steps _ _ (fast z k pos)⟩

variable (pm : PolyBound m) (pq : PolyBound q) (D : B.Prior)
    (d : Target.Selectors m q) (R : Nat) (L : Nat → Nat)

def pattern (z k : Nat) (t : Transcript (User (m z))) :=
  Assignment.label (B.row z k) R (Varying.positive q z) k (d z).2.2.1 t

def broad : PublicEvent m := fun z k t ↦
  Reach.event d z k t ∧ (D z k).Dense (L z+1) (B.pattern d R z k t)

def narrow : PublicEvent m := fun z k t ↦
  Reach.event d z k t ∧ ¬(D z k).Dense (L z+1) (B.pattern d R z k t)

theorem hits_eq {z k : Nat} {t : Transcript (User (m z))}
    (run : Replay.RealLog (q z) (Varying.positive q z) k t) :
    hits (B.pool pm pq D) d R z k t = (D z k).accepted (B.pattern d R z k t) := by
  ext a
  refine (hits_iff _ _ _).trans ?_
  have eq := (D z k).mem_accepted (a := a) (p := B.pattern d R z k t)
  rw [pattern,Assignment.valid_iff run] at eq
  exact eq.symm

theorem rich_eq : rich (B.pool pm pq D) d R L = B.broad D d R L := by
  funext z k t
  apply propext
  refine and_congr_right fun eligible ↦ ?_
  rw [B.hits_eq pm pq D d R eligible.2.2.1]
  exact Iff.rfl

theorem rare_eq : rare (B.pool pm pq D) d R L = B.narrow D d R L := by
  funext z k t
  apply propext
  refine and_congr_right fun eligible ↦ ?_
  rw [B.hits_eq pm pq D d R eligible.2.2.1,← not_le]
  exact Iff.rfl

end Library

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
