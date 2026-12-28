module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofCross

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound scanBound scan_poly)
open Neighborhood (Coord value)
open TracePlan (required Contains)
open BoundedProfile (restrict without)
open AncestorCheck (Token Candidate clash linked age)
open Levels.Retention (level)

variable {t : Transcript (User m)} {i j : Slot q} {c : Coord m q}
    {hh : 0 < h} {k d r l v : Nat} {M N : Profile m q} {B : Profile m q}
    {a : Address m q h} {x : User m} {s : View} {u : Option (Slot q)}

open Bands (Label Fixed threshold paths)
open Levels.Retention (Good)
open Replay.Nearby (Near)
variable {L : Label m q h r l} {w : Nat}

variable {f : Tokens m q l} {y z : Fin (l+1)}

open Finset
open Levels.Retention.Pairing (Matching Clear)
variable {J U : Finset (Fin (l+1))}

def arc (t : Transcript (User m)) (L : Label m q h r l) (y z : Fin (l+1)) :=
  Needs t L y z ∧ y ≠ z

def active (f : Tokens m q l) (w : Nat) :=
  univ.filter fun y ↦ w ≤ (f y).2.2.2.1.val

def Free (i : Slot q) (t : Transcript (User m)) (w : Nat) (L : Label m q h r l)
    (J : Finset (Fin (l+1))) : Prop :=
  ∀ P ⊆ J, CanSet i t w L P (J \ P)

theorem active_iff : y ∈ active f w ↔ w ≤ (f y).2.2.2.1.val := by simp [active]

theorem ListExact.free_iff (yes : ListExact hh k i t L f) (run : Replay.RealLog q hh k t)
    (full : (Evidence.byLog q h k t).optimal.keep i = h) (le : w ≤ k) :
    Free i t w L J ↔ J ⊆ active f w ∧ Clear (arc t L) J := by
  constructor
  · intro all
    have avail := ((yes.pattern run full le J _).mp (all J (Subset.refl _))).1
    refine ⟨fun y mem ↦ active_iff.mpr (avail y mem),?_⟩
    intro y hy z hz edge
    have skip := ((yes.pattern run full le {y} _).mp
      (all {y} (singleton_subset_iff.mpr hy))).2
    exact skip y (mem_singleton_self y) z
      (mem_sdiff.mpr ⟨hz,fun eq ↦ edge.2 (mem_singleton.mp eq).symm⟩) edge.1
  rintro ⟨sub,apart⟩ P inJ
  apply (yes.pattern run full le _ _).mpr
  refine ⟨fun y hy ↦ active_iff.mp (sub (inJ hy)),?_⟩
  intro y hy z hz need
  obtain ⟨mem,off⟩ := mem_sdiff.mp hz
  exact apart _ (inJ hy) _ mem ⟨need,fun eq ↦ off (eq ▸ hy)⟩

theorem no_chain (run : Replay.RealLog q hh k t) (ok : Fixed k i t L) {u : Fin (l+1)}
    (one : arc t L y z) (two : arc t L z u) : False := by
  obtain ⟨_,_,_,dst⟩ := (cross_of_needs run ok one.1 one.2).2
  obtain ⟨_,_,src,_⟩ := (cross_of_needs run ok two.1 two.2).2
  cases dst.symm.trans src

theorem paired (run : Replay.RealLog q hh k t) (ok : Fixed k i t L)
    {G : Finset (Fin (l+1) × Fin (l+1))} (valid : Matching (arc t L) J G) :
    2*G.card ≤ J.card := by
  have dis : Disjoint (G.image Prod.fst) (G.image Prod.snd) := by
    apply disjoint_left.mpr
    intro b left right
    obtain ⟨e,he,rfl⟩ := mem_image.mp left
    obtain ⟨d,hd,same⟩ := mem_image.mp right
    have edge := (valid.edges d hd).2.2
    rw [same] at edge
    exact no_chain run ok edge (valid.edges e he).2.2
  have sub : G.image Prod.fst ∪ G.image Prod.snd ⊆ J :=
    union_subset (image_subset_iff.mpr fun e he ↦ (valid.edges _ he).1)
      (image_subset_iff.mpr fun e he ↦ (valid.edges _ he).2.1)
  have le := card_le_card sub
  rwa [card_union_of_disjoint dis,card_image_iff.mpr valid.left,
    card_image_iff.mpr valid.right,← two_mul] at le

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof
