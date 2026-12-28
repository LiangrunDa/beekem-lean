module

public import Proofs.BeeKEM.Security.SelectLevelsSharedInputs

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset TracePlan
open Names (Region Real)
open Neighborhood (Coord value)
open Exposure (revealed)
open Replay.Mixed (Seed encode)

variable {i j : Slot q} {hh : 0 < h} {k l : Nat} {p s : Region m}
    {t r : Transcript (User m)} {M N : Profile m q} {x : Coord m q}

abbrev Sheet (m q : Nat) := Slot q → Cone.Stamp m ⊕ Nat

def heightAt (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (j : Slot q) :=
  max 1 ((required hh i t).keep j)

def Meets (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (H : Sheet m q) :=
  ∀ j < i, IsUpdate t.log (j.val+1) →
    match H j with
    | .inl v => Cone.stamp (j.val+1) t = v
    | .inr a => heightAt hh i t j = a

def Consistent (hh : 0 < h) (i : Slot q) (p : Region m) :=
  ∀ k t, p k t → ∀ l r, p l r → ∀ j < i,
    IsUpdate t.log (j.val+1) → IsUpdate r.log (j.val+1) →
    Cone.stamp (j.val+1) t = Cone.stamp (j.val+1) r ∨ heightAt hh i t j = heightAt hh i r j

theorem consistent {H : Sheet m q} (same : ∀ k t, p k t → Meets hh i t H) :
    Consistent hh i p := by
  intro k t ht l r hr j lt one two
  have a := same k t ht j lt one
  have b := same l r hr j lt two
  cases eq : H j <;> rw [eq] at a b
  · exact .inl (a.trans b.symm)
  exact .inr (a.trans b.symm)

theorem Consistent.common (ok : Consistent hh i p) (real : Real hh i p) :
    CommonInputs hh i p := by
  intro k t ht l r hr j lt one two high low
  rcases ok k t ht l r hr j lt one two with eq|eq
  · exact Cone.inputs_eq (k := k) (k' := l) (real k t ht).1 (real l r hr).1 one two eq (mem_insert_self ..)
  exact ((max_lt high low).ne (eq.trans (max_eq_right high.le))).elim

theorem aligned {H : Sheet m q} (real : Real hh i p)
    (same : ∀ k t, p k t → Meets hh i t H) : Aligned hh i p :=
  ((consistent same).common real).aligned real

def Records (i : Slot q) (t : Transcript (User m)) (R : Slot q → Cone.Stamp m) :=
  ∀ j < i, IsUpdate t.log (j.val+1) → Cone.stamp (j.val+1) t = R j

theorem of_records (hh : 0 < h) {R : Slot q → Cone.Stamp m} (yes : Records i t R) :
    Meets hh i t (fun j ↦ .inl (R j)) := fun j lt hit ↦ yes j lt hit

theorem of_shallow (hh : 0 < h)
    (low : ∀ j < i, IsUpdate t.log (j.val+1) → (required hh i t).keep j ≤ 1) :
    Meets hh i t (fun _ ↦ .inr 1) := fun j lt up ↦ max_eq_left (low j lt up)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows
