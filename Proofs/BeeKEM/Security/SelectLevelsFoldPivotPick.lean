module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPivotCount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

namespace Personal

open LayerCuts (cut cuts mem_cuts)
variable {s H U V : Finset (User m)} {B C : Table m q} {w : Nat}

def active (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  payers k i t ∪ keepers i t

theorem fails_active (h : x ∈ defects B k i t) : x ∈ active k i t := by
  by_contra no
  obtain ⟨unpaid,free⟩ := not_or.mp (mt mem_union.mpr no)
  exact sound_at.mpr ⟨fun j eq ↦ (free (keeper_iff.mpr ⟨j,eq⟩)).elim,
    fun j due ↦ (unpaid (payer_iff.mpr ⟨j,due⟩)).elim⟩ h

def other (s H : Finset (User m)) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  active k i t \ (s ∪ H)

noncomputable def bad (B : Table m q) (s H : Finset (User m)) (k : Nat) (i : Slot q)
    (t : Transcript (User m)) := defects B k i t \ (s ∪ H)

theorem free : Disjoint H (other s H k i t) :=
  disjoint_left.mpr fun _ mem no ↦ (mem_sdiff.mp no).2 (mem_union_right _ mem)

def combine (B C : Table m q) (U V : Finset (User m)) (r : Perms m q) : Table m q :=
  pick (pick B C V) (table r) U

theorem correct {r : Perms m q} (first : H ⊆ U ∧ Disjoint U (other s H k i t))
    (second : bad B s H k i t ⊆ V ∧ Disjoint V (bad C s H k i t))
    (pivots : r ∈ works H k i t) : defects (combine B C U V r) k i t ⊆ s := by
  have most : defects (pick B C V) k i t ⊆ s ∪ H := pick_iff.mpr second
  refine pick_iff.mpr ⟨?_,?_⟩
  · intro x hx
    obtain ⟨no,out⟩ := mem_sdiff.mp hx
    exact first.1 ((mem_union.mp (most no)).resolve_left out)
  refine first.2.mono_right ?_
  intro x hx
  obtain ⟨no,out⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨fails_active no,fun inc ↦ sound_at.mpr
    (right pivots ((mem_union.mp inc).resolve_left out)) no⟩

noncomputable def cost (B C : Table m q) (s H : Finset (User m)) (k : Nat) (i : Slot q)
    (t : Transcript (User m)) :=
  Separator.fee H (other s H k i t) *
    Separator.fee (bad B s H k i t) (bad C s H k i t) * bill H k i t

end Personal

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
