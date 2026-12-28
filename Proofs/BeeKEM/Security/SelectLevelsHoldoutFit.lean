module

public import Proofs.BeeKEM.Security.SelectLevelsHoldoutTop

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Holdout

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open TracePlan (Contains)
open Evidence (Stronger gather)
open Interleave (advice encode_eq)

variable {Ω I X : Type} {v : Bool → Ω → X} {p : X → Prop} {k r N L : Nat}

variable {J : Type} [Fintype I] {hit : I → X → Prop} {decode : Finset I → I}

noncomputable def fit (hit : I → X → Prop) (x : J → X) : Finset I := by
  classical
  exact univ.filter (fun i ↦ ∀ j, hit i (x j))

theorem mem_fit {i : I} {x : J → X} :
    i ∈ fit hit x ↔ ∀ j, hit i (x j) := by
  classical
  simp only [fit,mem_filter,mem_univ,true_and]

def Compresses (hit : I → X → Prop) (decode : Finset I → I) (L : Nat) :=
  ∀ N, 0 < N → L ≤ N → ∀ x : Fin N → X, (∃ i, ∀ j, hit i (x j)) →
    ∃ T : Finset (Fin N), T.card = L ∧
      ∀ j, hit (decode (fit hit (fun a : ↥T ↦ x a.val))) (x j)

theorem select_indices {Y : Type} (x : Fin N → Y) {U : Finset Y}
    (sub : (↑U : Set Y) ⊆ Set.range x) (low : U.card ≤ L) (room : L ≤ N) :
    ∃ T : Finset (Fin N), T.card = L ∧ ∀ y ∈ U, ∃ j : ↥T, x j.val = y := by
  classical
  choose f eq using fun y : ↥U ↦ sub y.property
  let A := univ.image f
  have cap : A.card ≤ L :=
    card_image_le.trans (by simpa only [card_univ,Fintype.card_coe] using low)
  obtain ⟨T,all,_,size⟩ := exists_subsuperset_card_eq (subset_univ A) cap
    (by simpa only [card_univ,Fintype.card_fin] using room)
  refine ⟨T,size,fun y mem ↦ ?_⟩
  let j : ↥U := ⟨y,mem⟩
  exact ⟨⟨f j,all (mem_image_of_mem f (mem_univ _))⟩,eq j⟩

theorem table_compression (m h k : Nat) (i : Slot q) :
    Compresses (SharedSample.serves (m := m) h k i) (top i) (dimension m i) := by
  intro N pos room x all
  let Y := fun j ↦ Evidence.byLog q h k (x j)
  let C := Set.range Y
  have ne : C.Nonempty := ⟨_,⟨0,pos⟩,rfl⟩
  obtain ⟨c,covers⟩ := all
  have joint : Evidence.Joint C i := by
    refine ⟨encode i c,(Replay.Mixed.deep i c).ge,?_⟩
    rintro _ ⟨j,rfl⟩
    exact covers j
  obtain ⟨U,sub,size,keep⟩ := compress ne joint
  obtain ⟨T,card,all⟩ := select_indices Y sub size room
  refine ⟨T,card,fun j ↦ keep _ ?_ ?_ (Y j) ⟨j,rfl⟩⟩
  · exact fun b yes ↦ mem_fit.mpr fun a ↦ yes (Y a.val) ⟨a.val,rfl⟩
  intro b mem E inU
  obtain ⟨a,rfl⟩ := all E inU
  exact mem_fit.mp mem a

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Holdout
