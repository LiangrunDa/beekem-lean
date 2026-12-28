module

public import Proofs.BeeKEM.Security.SelectLevelsSharedSheet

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

theorem constant_column {X A B : Type} [Nonempty B] {u : X → A} {v : X → B}
    {P : X → Prop} (pair : ∀ x, P x → ∀ y, P y → u x = u y ∨ v x = v y) :
    ∃ c : A ⊕ B, ∀ x, P x → match c with
      | .inl a => u x = a
      | .inr b => v x = b := by
  by_cases any : ∃ x, P x
  · obtain ⟨x,hx⟩ := any
    by_cases all : ∀ z, P z → u z = u x
    · exact ⟨.inl (u x),all⟩
    push Not at all
    obtain ⟨y,hy,diff⟩ := all
    have eq := (pair y hy x hx).resolve_left diff
    refine ⟨.inr (v x),fun z hz ↦ ?_⟩
    rcases pair z hz x hx with h|h
    · exact ((pair z hz y hy).resolve_left (fun e ↦ diff (e.symm.trans h))).trans eq
    exact h
  obtain ⟨b⟩ := ‹Nonempty B›
  exact ⟨.inr b,fun x hx ↦ (any ⟨x,hx⟩).elim⟩

theorem consistent_iff : Consistent hh i p ↔ ∃ H : Sheet m q, ∀ k t, p k t → Meets hh i t H := by
  refine ⟨?_,fun ⟨_,all⟩ ↦ consistent all⟩
  intro ok
  let active (j : Slot q) (w : Nat × Transcript (User m)) :=
    p w.1 w.2 ∧ j < i ∧ IsUpdate w.2.log (j.val+1)
  choose H use using fun j ↦ constant_column (P := active j)
    (u := fun w ↦ Cone.stamp (j.val+1) w.2) (v := fun w ↦ heightAt hh i w.2 j)
    (fun w hw y hy ↦ ok _ _ hw.1 _ _ hy.1 j hw.2.1 hw.2.2 hy.2.2)
  refine ⟨H,fun k t ht j lt up ↦ ?_⟩
  have found := use j (k,t) ⟨ht,lt,up⟩
  cases eq : H j <;> rw [eq] at found <;> exact found

abbrev Template (m q : Nat) := Sheet m q × Finset (Coord m q)

def Accepts (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))
    (D : Template m q) := Meets hh i t D.1 ∧ Fits hh k i t D.2

theorem template_iff :
    (∃ D : Template m q, ∀ k t, p k t → Accepts hh k i t D) ↔
      Consistent hh i p ∧ Safe hh i p := by
  constructor
  · rintro ⟨D,all⟩
    exact ⟨consistent (H := D.1) fun k t ht ↦ (all k t ht).1,fun k t ht l r hr ↦
      Disjoint.mono_left (all k t ht).2.1 (all l r hr).2.2⟩
  rintro ⟨same,safe⟩
  obtain ⟨H,all⟩ := consistent_iff.mp same
  exact ⟨(H,chosen (join hh i p)),fun k t ht ↦ ⟨all k t ht,chosen_sub (le ht),
    free_iff.mp (safe_iff.mp safe k t ht)⟩⟩

theorem one_iff (real : Real hh i p) (same : Consistent hh i p) :
    Names.Joint h i p ↔ ∃ D : Template m q, ∀ k t, p k t → Accepts hh k i t D := by
  rw [template_iff,and_iff_right same,joint_iff real ((same.common real).aligned real)]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows
