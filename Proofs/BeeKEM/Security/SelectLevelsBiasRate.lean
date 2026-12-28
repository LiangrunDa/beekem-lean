module

public import Proofs.BeeKEM.Security.SelectLevelsBiasGroups

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Neighborhood (Coord value delta distance mem_delta radix)
open CoveringArray (Agrees)
open Cover (touched)
open Wallet

open Groups Phase.Private.Single
variable {L d R k : Nat} {i : Slot q} {t : Transcript (User m)}
    {T : CoveringArray.Table (Coord m q) L}

def board (T : CoveringArray.Table (Coord m q) L) : Board m q (radix m q * L) where
  mask i a :=
    let p : Fin (radix m q) × Fin L := finProdFinEquiv.symm a
    patch i p.1.val (T p.2)
  changes a := T (finProdFinEquiv.symm a).2
  active _ _ := patch_active

theorem board_iff (cover : Covers d R T) (small : (touched i t.log).card ≤ d*R) :
    (∃ a, (board T).Good R k i t a) ↔ ¬ Blocked k i t ∧ ¬ Crossed (serial m q) R k i t := by
  rw [← fit_iff cover small]
  constructor
  · rintro ⟨a,ok⟩
    let p : Fin (radix m q) × Fin L := finProdFinEquiv.symm a
    exact ⟨p.1,p.2,ok⟩
  rintro ⟨a,j,ok⟩
  refine ⟨finProdFinEquiv (a,j),?_⟩
  simpa only [Board.Good,board,Equiv.symm_apply_apply] using ok

theorem cleared_iff (cover : Covers d R T) (small : (touched i t.log).card ≤ d*R) :
    (board T).cleared R k i t ↔ ¬ Blocked k i t ∧ ¬ Crossed (serial m q) R k i t := by
  rw [Board.cleared,board_iff cover small]
  refine or_iff_left_of_imp ?_
  exact fun free ↦ (variations_iff (serial m q) R).mp
    ((variations_cleared (serial m q) R).mp (.inr free))

theorem touched_le (hit : Screen.Accept k i.val t) (len : t.log.length ≤ q+1) :
    (touched i t.log).card ≤ q-1 := by
  obtain ⟨x,c,ask⟩ := hit.2.1
  obtain ⟨y,up⟩ := hit.2.2
  have bound := Cover.count_marked i t.log x y c ask up
  omega

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q) (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (S : Sources P Unit)
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h)
    (locked : ∃ d : Target.Choice m q, i = d.2.2.1 ∧ ∀ tags, Target.Before d (A tags))

include limit room locked in
theorem missed (cover : Covers d R T) (cost : q-1 ≤ d*R) :
    ((board T).groups R k i h).missedRate hh K e f k A i S =
      crossingRate R hh K e f k A i S := by
  rw [missed_original _ hh K e f k A i limit room S locked]
  funext b
  unfold crossingRate originalRate
  congr 1
  ext w
  refine and_congr_right fun hit ↦ ?_
  let B := A (Derived.tags w.1)
  have le := (limit (Derived.tags w.1)).length ((generate m q h hh K e).derived f).game
    k (fun _ ↦ b) w
  have low := (touched_le (i := i) hit le).trans cost
  have eq := (board T).admitted R k i hh K e f w.1 w.2 (fun _ ↦ b) B (limit _) room
  exact (not_congr (eq.symm.trans (cleared_iff cover low))).trans
    (by rw [not_and_or,not_not,not_not])

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased
