module

public import Proofs.BeeKEM.Security.SelectLevelsLeafExtend

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafChoice

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Cover (touched)
open Replay.Mixed (Seed)
open Replay.Nearby (different edits Near pending)
open TracePlan (required Contains)

variable {E : Evidence m q h} {M N : Profile m q} {i j : Slot q}
    {t : Transcript (User m)} {k R : Nat} {a : Coord m q} {b : User m}

variable {W : Nat}

def cost (hh : 0 < h) (F : Mask m q) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  (edits i t (seed hh F) (extend (Evidence.byLog q h k t) F (required hh i t))).card

def references (hh : 0 < h) (F : Fin W → Mask m q) := fun a ↦ seed hh (F a)

theorem mandatory_valid (hh : 0 < h) (top : (Evidence.byLog q h k t).optimal.keep i = h) :
    (Evidence.byLog q h k t).Valid (required hh i t) := by
  obtain ⟨ready,free⟩ := (TracePlan.full_iff hh).mp top
  exact TracePlan.transfer (TracePlan.required_valid hh ready) free

theorem near_iff (hh : 0 < h) (F : Fin W → Mask m q) :
    Near (references hh F) k R i t ↔
    (Evidence.byLog q h k t).optimal.keep i = h ∧ ∃ a, cost hh (F a) k i t ≤ R := by
  constructor
  · intro yes
    refine ⟨yes.full,?_⟩
    obtain ⟨a,N,v,d,_,few⟩ := yes
    exact ⟨a,(card_le_card (edits_subset (F a) hh (TracePlan.least_required hh v d.ge) v)).trans few⟩
  rintro ⟨top,a,low⟩
  have ok := mandatory_valid hh top
  have cap := extended_cap (F a) (E := Evidence.byLog q h k t) hh (TracePlan.required_cap hh i t)
  refine ⟨a,_,valid (F a) ok,le_antisymm (cap i) ?_,cap,low⟩
  exact (TracePlan.required_deep hh i t).ge.trans ((enhanced _ _ _).2 i)

def uniform (m q : Nat) (x y : Bool) : Mask m q := ⟨fun _ ↦ x,fun _ ↦ y⟩

def choices (m q : Nat) (a : Fin 4) : Mask m q :=
  uniform m q (decide (a.val % 2 = 1)) (decide (2 ≤ a.val))

theorem has_choice (m q : Nat) (x y : Bool) :
    ∃ a, choices m q a = uniform m q x y := by
  cases x <;> cases y
  · exact ⟨0,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨1,rfl⟩
  exact ⟨3,rfl⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafChoice
