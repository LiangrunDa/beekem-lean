module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRichCell

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Frequent

variable [DecidableEq V] {C : X → Finset V} {S T U : Finset V} {l : Nat}

variable {F : Finset (Finset V)}

theorem rare (no : ¬Rich C A e S) :
    ∃ U ⊆ S, (cell C A S U).card ≤ e := by
  classical
  by_contra! h
  exact no h

theorem select [DecidableEq X] (weight : Finset V → Nat)
    (no : ∀ S ∈ F, ¬Rich C A (weight S) S) :
    ∃ B : Finset X, B ⊆ A ∧ B.card ≤ ∑ S ∈ F, weight S ∧
      ∀ S ∈ F, ¬ ((A \ B).image C).Shatters S := by
  classical
  have pick (S : Finset V) : ∃ U ⊆ S, S ∈ F → (cell C A S U).card ≤ weight S := by
    by_cases m : S ∈ F
    · obtain ⟨U,sub,few⟩ := rare (no S m)
      exact ⟨U,sub,fun _ ↦ few⟩
    exact ⟨∅,empty_subset _,fun h ↦ (m h).elim⟩
  choose U sub few using pick
  let B := F.biUnion fun S ↦ cell C A S (U S)
  refine ⟨B,?_,card_biUnion_le.trans (sum_le_sum few),?_⟩
  · intro x h
    obtain ⟨_,_,mem⟩ := mem_biUnion.mp h
    exact (mem_cell.mp mem).1
  intro S h yes
  obtain ⟨T,m,eq⟩ := yes (sub S)
  obtain ⟨x,mem,rfl⟩ := mem_image.mp m
  obtain ⟨on,out⟩ := mem_sdiff.mp mem
  exact out (mem_biUnion.mpr ⟨S,h,mem_cell.mpr ⟨on,(inter_comm ..).trans eq⟩⟩)

theorem avoid [DecidableEq X] (no : ∀ S ∈ F, ¬Rich C A e S) :
    ∃ B : Finset X, B ⊆ A ∧ B.card ≤ F.card * e ∧
      ∀ S ∈ F, ¬ ((A \ B).image C).Shatters S := by
  simpa only [sum_const,smul_eq_mul] using select (C := C) (A := A) (F := F)
    (fun _ ↦ e) no

theorem prune [DecidableEq X] {W : Finset (Finset V)} (weight : Finset V → Nat)
    (no : ∀ S ∈ F, ¬Rich C A (weight S) S)
    (border : ∀ S ∉ W, ∃ T ∈ F, T ⊆ S) :
    ∃ B : Finset X, B ⊆ A ∧ B.card ≤ ∑ S ∈ F, weight S ∧
      ((A \ B).image C).card ≤ W.card := by
  obtain ⟨B,sub,low,ok⟩ := select weight no
  refine ⟨B,sub,low,(card_le_card_shatterer _).trans (card_le_card ?_)⟩
  intro S h
  by_contra out
  obtain ⟨T,m,le⟩ := border S out
  exact ok T m ((mem_shatterer.mp h).mono_right le)

end Frequent

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
