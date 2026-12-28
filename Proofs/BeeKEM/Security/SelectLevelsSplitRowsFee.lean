module

public import Proofs.BeeKEM.Security.SelectLevelsSplitRowsMix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SplitRows

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Cover (touched)
open Replay.Mixed (Seed encode)
open LeafChoice (blocked)
open TracePlan (required)
open Names (mandatory mask)
open Intervals (bias bill sample mix)
open RowBox (roof)
open Density (Dense)
open Levels.Retention (want level Good)

variable {i j : Slot q} {hh : 0 < h} {k B L r : Nat} {t : Transcript (User m)}
    {A : Finset (User m)} {w : Intervals.Weight} {c : Seed m q h}
    {α : Type} [Fintype α]

open Strata (flat)
open Intervals (component premium)

def column (h : Nat) (M : Profile m q) (T : Finset (Coord m q)) :=
  flat m q (Intervals.cap h M T)

variable {M : Profile m q}

noncomputable def charge (E : Evidence m q h) (M : Profile m q) (T : Finset (Coord m q)) :=
  bill (column h M T) M (roof E M) T

noncomputable def rowFee (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  charge (Evidence.byLog q h k t) (required hh i t) (positions i t)

def masks (m q h : Nat) :=
  draw (Intervals.prior (flat m q (h := h)))

theorem fixed (hh : 0 < h) (good : Good (Evidence.byLog q h k t) i M)
    (fits : InRange (Evidence.byLog q h k t) M A)
    (bound : Intervals.bounds c M (positions i t))
    (cheap : bill c M (roof (Evidence.byLog q h k t)
      M) (positions i t) ≤ B) :
    Dense (fun u ↦ splice A (Intervals.fixed c u))
      ((Fintype.card (Coord m q)+1)*Intervals.budget B) k 0 i t := by
  have : ∀ j : Intervals.Options m q, Nonempty ((bias j.val).Space m q h) :=
    Intervals.random_live m q h
  let f := fun j : Intervals.Options m q ↦
    fun u ↦ splice A (Intervals.random c j u)
  let j : Intervals.Options m q :=
    ⟨Intervals.choice c M (roof (Evidence.byLog q h k t)
      M) (positions i t),Nat.lt_succ_of_le Intervals.choice_le⟩
  let w := bias j.val
  have : Nonempty (Fin (w.size h)) := ⟨⟨0,w.size_pos h⟩⟩
  have pays := Intervals.choose_fits (RowBox.lower_le good) bound cheap
  have yes : Dense (f j) (Intervals.budget B) k 0 i t := dense (w.seed c) good fits
    ((w.paid_iff hh (RowBox.lower_le good) bound).mpr pays.2)
  have ok := (Intervals.component_iff (f := f) (j := j)).mpr yes
  have all := Intervals.mix_dense (f := component f) (y := j) ok
  rw [show Fintype.card (Intervals.Options m q) = _ from Fintype.card_fin _] at all
  exact all

theorem prior (hh : 0 < h) (good : Good (Evidence.byLog q h k t) i M)
    (fits : InRange (Evidence.byLog q h k t) M A)
    (paid : charge (Evidence.byLog q h k t) M (positions i t) ≤ B) :
    Dense (fun u ↦ splice A (Intervals.prior (flat m q (h := h)) u))
      (premium m q (h+1) B) k 0 i t := by
  let l := Intervals.cap h M (positions i t)
  have yes := fixed (c := flat m q l) hh good fits (Intervals.cap_bounds good.2.2) paid
  have all := Intervals.mix_dense
    (f := fun a : Fin (h+1) ↦ fun u ↦ splice A (Intervals.fixed (flat m q a) u)) (y := l) yes
  rw [Fintype.card_fin] at all
  exact all

def rate (m q h L B : Nat) := L * ((m+2)*premium m q (h+1) B)

theorem rate_pos (m q h : Nat) (left : 0 < L) (right : 0 < B) :
    0 < rate m q h L B := by
  unfold rate premium Intervals.budget
  positivity

theorem masks_dense (top : (Evidence.byLog q h k t).optimal.keep i = h)
    (low : separation hh k i t ≤ L) (paid : rowFee hh k i t ≤ B) :
    Dense (masks m q h) (rate m q h L B) k 0 i t := by
  have good := Retention.mandatory hh top
  have yes := draw_dense (F := Intervals.prior (flat m q (h := h))) good
    (fun _ fits ↦ prior hh good fits paid)
  exact yes.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ low))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SplitRows
