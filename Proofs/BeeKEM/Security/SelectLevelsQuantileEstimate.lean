module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileOrder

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

variable {D : Finset (w.Space m q h)} {F : w.Space m q h → Profile m q}

theorem bill_bound (price : w.price c M N T ≤ (B : ℝ)^16) : bill c M N T ≤ B^32 := by
  have pos : 0 ≤ w.price c M N T := by unfold Weight.price; positivity
  have hi := (bill_le_price w).trans (pow_le_pow_left₀ pos price 2)
  rw [← pow_mul] at hi
  exact_mod_cast hi

theorem estimate (hh : 0 < h) (base : w.base = 1)
    (ok : Fintype.card (w.Space m q h) ≤ B * D.card)
    (sep : Separate F)
    (yes : ∀ u ∈ D, Good (Evidence.byLog q h k t) i (F u))
    (agree : ∀ a ∈ T, ∀ u ∈ D, level (F u) a = want (sample (w.seed c) u) a) :
    let E := Evidence.byLog q h k t
    let M := center h D F
    Good E i M ∧ w.Fits c M (roof E M) T (B^32) ∧ bill c M (roof E M) T ≤ B^32 := by
  intro E M
  let : Nonempty (Fin (w.size h)) := ⟨⟨0,w.size_pos h⟩⟩
  have pos := Average.positive ok
  have valid := good pos yes
  have high (a) (ha : a ∈ T) :
      Many D fun u ↦ level M a ≤ want (sample (w.seed c) u) a :=
    (levels (D := D) (h := h) (F := F) a).mono fun u hu le ↦ le.trans_eq (agree a ha u hu)
  have fit : bounds c M T := by
    intro a ha
    obtain ⟨u,_,le⟩ := (high a ha).some pos
    rw [want_sample,w.want_seed] at le
    exact le.trans (w.draw_cap _ _)
  have low := Weight.frequent_lower hh base ok fit fun a ha ↦ many_iff.mp (high a ha)
  have upper : Real.exp (w.upper c (roof E M) T / 2) ≤ (B : ℝ)^8 := by
    refine Weight.gated_upper hh base order (gate E D F) ok
      (fun _ _ _ _ le ↦ past (D := D) E sep le) ?_ ?_
    · intro a ha u hu act
      rw [← agree a ha u hu]
      exact forced (D := D) (F := F) (a := a) (x := u) (yes u hu) act
    intro a _
    have aux := often (k := k) (t := t) (h := h) (F := F) pos a
    convert aux using 1
    congr 6
  have price := Weight.price_bound (c := c) (N := roof E M) low upper
  exact ⟨valid,Weight.fits_bound base (RowBox.lower_le valid) fit price,bill_bound price⟩

end Quantile

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
