module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileMix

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

abbrev Options (m q : Nat) := Fin (Fintype.card (Coord m q)+1)

def random (c : Seed m q h) (j : Options m q) :=
  sample ((bias j.val).seed c)

def fixed (c : Seed m q h) := mix (component (random c))

def prior (C : Fin W → Seed m q h) := mix fun a ↦ fixed (C a)

theorem random_live (m q h : Nat) (j : Options m q) :
    Nonempty ((bias j.val).Space m q h) :=
  ⟨fun _ ↦ ⟨0,(bias j.val).size_pos h⟩⟩

theorem fixed_dense (hh : 0 < h) (ok : Affordable c B k R i t) :
    Dense (fixed c) ((Fintype.card (Coord m q)+1) * budget B) k R i t := by
  let : ∀ j : Options m q, Nonempty ((bias j.val).Space m q h) := random_live m q h
  obtain ⟨j,pay⟩ := bias_of_affordable ok
  have yes := (component_iff (f := random c) (j := j)).mpr ((bias j.val).admits_dense hh pay)
  have hi := mix_dense (f := component (random c)) (y := j) yes
  simpa only [fixed,Options,Fintype.card_fin] using hi

theorem fixed_component (yes : Dense (fixed c) B k R i t) :
    ∃ j : Options m q, Dense (sample ((bias j.val).seed c)) B k R i t := by
  let : ∀ j : Options m q, Nonempty ((bias j.val).Space m q h) := random_live m q h
  obtain ⟨j,hit⟩ := of_mix yes
  exact ⟨j,(component_iff (f := random c) (j := j)).mp hit⟩

def premium (m q W B : Nat) := W * ((Fintype.card (Coord m q)+1) * budget B)

variable {C : Fin W → Seed m q h}

theorem prior_dense (hh : 0 < h) (ok : ∃ a, Affordable (C a) B k R i t) :
    Dense (prior C) (premium m q W B) k R i t := by
  obtain ⟨a,pay⟩ := ok
  have dense := mix_dense (f := fun a ↦ fixed (C a)) (y := a) (fixed_dense hh pay)
  rw [Fintype.card_fin] at dense
  exact dense

theorem prior_component (pos : 0 < W) (yes : Dense (prior C) B k R i t) :
    ∃ a, ∃ j : Options m q, Dense (sample ((bias j.val).seed (C a))) B k R i t := by
  let : Nonempty (Fin W) := ⟨⟨0,pos⟩⟩
  obtain ⟨a,ok⟩ := of_mix yes
  exact ⟨a,fixed_component ok⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
