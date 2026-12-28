module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileZero

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required Contains)
open Cover (touched)
open Levels.Retention (Good level want)
open RowBox (CloseTo roof)
open Density (Needed Works Dense)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {B : Nat} {w : Weight}

namespace Quantile

open scoped Classical

variable {X : Type} {D : Finset X} {F : X → Profile m q}

variable {Y : Type} [Fintype X] [Nonempty X] [Fintype Y]

theorem shared_part (ok : Fintype.card X ≤ B * D.card)
    (p : Y → Prop) (sets : Y → Finset X)
    (cover : ∀ u ∈ D, ∃ y, p y ∧ u ∈ sets y) :
    ∃ y, p y ∧ Fintype.card X ≤ B * Fintype.card Y * (sets y).card := by
  let S := univ.filter p
  obtain ⟨x,hx⟩ := card_pos.mp (Average.positive ok)
  obtain ⟨z,hz,_⟩ := cover x hx
  have ne : S.Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  obtain ⟨y,hy,hi⟩ := S.exists_max_image (fun y ↦ (sets y).card) ne
  have sub : D ⊆ S.biUnion sets := by
    intro u hu
    obtain ⟨a,ha,mem⟩ := cover u hu
    exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,mem⟩
  refine ⟨y,(mem_filter.mp hy).2,ok.trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ((card_le_card sub).trans
    ((card_biUnion_le_card_mul _ _ _ hi).trans (Nat.mul_le_mul_right _ (card_le_univ _))))

theorem share {p : X → Seed m q h} (yes : Dense p B k R i t)
    (f : Y → Prop) (g : Y → X → Seed m q h)
    (expand : ∀ u, Density.Serves k R i (p u) t →
      ∃ y, f y ∧ Density.Serves k 0 i (g y u) t) :
    ∃ y, f y ∧ Dense (g y) (B * Fintype.card Y) k 0 i t := by
  let index := fun r ↦ Density.index (Evidence.byLog q h k t) i (touched i t.log) r
  refine shared_part (D := Density.accepted p (index R)) yes f
    (fun y ↦ Density.accepted (g y) (index 0)) ?_
  intro u hu
  obtain ⟨y,ok,done⟩ := expand u (Density.accept_iff.mp (Density.mem_accepted.mp hu))
  exact ⟨y,ok,Density.mem_accepted.mpr (Density.accept_iff.mpr done)⟩

end Quantile

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
