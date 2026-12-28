module

public import Proofs.BeeKEM.Security.SelectLevelsNearbyAll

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

open Replay.Nearby (Near pending)
open Replay.Mixed (Seed)

structure Expansion (m q R : Nat → Nat) where
  refs : Nat → References m q
  radius : Nat → Threshold R
  bound : Nat → Nat
  poly : PolyBound bound
  fits : ∀ n z, (refs n).width z ≤ bound z
  grow : ∀ n z k i t, Near ((refs n).table z k) k ((radius n).val z k) i t →
    Near ((refs (n+1)).table z k) k ((radius (n+1)).val z k) i t

variable {R : Nat → Nat}

namespace Expansion

variable (C : Expansion m q R) (j : Nat → Nat) (d : Target.Selectors m q)

def selection : References m q where
  width z := (C.refs (j z)).width z
  poly := by
    obtain ⟨p,l,le⟩ := C.poly
    exact ⟨p,l,fun z hz ↦ (C.fits (j z) z).trans (le z hz)⟩
  table z k := (C.refs (j z)).table z k

def thresholds : Threshold R where
  val z k := (C.radius (j z)).val z k
  le z k := (C.radius (j z)).le z k

def tail (n : Nat) : PublicEvent m := (C.refs n).pending (C.radius n) d

def layer (n : Nat) : PublicEvent m := fun z k t ↦ C.tail d n z k t ∧ ¬ C.tail d (n+1) z k t

theorem selection_eq (z k : Nat) :
    (C.selection j).pending (C.thresholds j) d z k = C.tail d (j z) z k := rfl

theorem sub (n z k : Nat) (t : Transcript (User (m z))) :
    C.tail d (n+1) z k t → C.tail d n z k t :=
  fun no ↦ ⟨no.1,fun ok ↦ no.2.1 (C.grow n z k _ t ok),no.2.2⟩

theorem layer_iff (n z k : Nat) (t : Transcript (User (m z))) :
    C.layer d n z k t ↔
      Screen.Accept k (d z).2.2.1.val t ∧ ¬ (Profile.entire (m z) (q z)).OutsideWallet t.log k ∧
      (¬ Near ((C.refs n).table z k) k ((C.radius n).val z k) (d z).2.2.1 t) ∧
        Near ((C.refs (n+1)).table z k) k ((C.radius (n+1)).val z k) (d z).2.2.1 t := by
  constructor
  · rintro ⟨⟨hit,no,paid⟩,yes⟩
    exact ⟨hit,paid,no,by_contra fun miss ↦ yes ⟨hit,miss,paid⟩⟩
  rintro ⟨hit,paid,no,yes⟩
  exact ⟨⟨hit,no,paid⟩,fun miss ↦ miss.2.1 yes⟩

end Expansion

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
