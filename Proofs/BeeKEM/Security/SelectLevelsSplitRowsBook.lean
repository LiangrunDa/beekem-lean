module

public import Proofs.BeeKEM.Security.SelectLevelsSplitRowsCount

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

open Replay.Nearby (Near)

def width (m q h L B : Nat) := rate m q h L B * Density.length m q h

theorem covering (m q h : Nat) (left : 0 < L) (right : 0 < B) :
    ∃ C : Fin (width m q h L B) → Seed m q h, Density.Covers (masks m q h)
      (rate m q h L B) C := by
  let : ∀ j : Intervals.Options m q, Nonempty ((bias j.val).Space m q h) :=
    Intervals.random_live m q h
  obtain ⟨_,yes⟩ := Density.exists_directory (masks m q h) _ (rate_pos m q h left right)
  exact ⟨_,yes⟩

noncomputable def book (m q h : Nat) (left : 0 < L) (right : 0 < B) :=
  (covering m q h left right).choose

theorem near (hh : 0 < h) (left : 0 < L) (right : 0 < B) (ok : enough q h k L B i t) :
    Near (book m q h left right) k 0 i t :=
  (covering m q h left right).choose_spec _ _ _ _ (enough_dense hh ok)

theorem serve (run : Replay.RealLog q hh k t) (left : 0 < L) (right : 0 < B)
    (ok : enough q h k L B i t) :
    ∃ a, (Evidence.byLog q h k t).Valid (encode i (book m q h left right a)) := by
  obtain ⟨a,ha⟩ := (RowBox.near_iff _).mp (near hh left right ok)
  exact ⟨a,(Density.serves_zero run).mp ha⟩

theorem checked (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (ok : enough q h k L B i t) : TracePlan.CheckedOld hh k i t := by
  obtain ⟨p,mem⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le ok))
  obtain ⟨a,M,good,_⟩ := mem_qualified.mp mem
  exact (run.checked hit).mp good.full

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SplitRows
