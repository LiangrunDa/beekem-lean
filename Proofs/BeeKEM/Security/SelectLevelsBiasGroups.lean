module

public import Proofs.BeeKEM.Security.SelectLevelsBiasBoard

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Neighborhood (Coord value delta distance mem_delta radix)
open CoveringArray (Agrees)
open Cover (touched)
open Wallet

open Profile (entire rowsOf)
open Select.Meter (Classifier)

namespace Board

variable {L : Nat} (C : Board m q L) (R k : Nat) (i : Slot q) (t : Transcript (User m))

def groups (h : Nat) : Groups m q (L+1) :=
  ⟨fun _ t ↦ Wallet.label (C.search R k i t).value,
    fun r ↦ rowsOf h (Fin.cases (entire m q) (C.mask i) r)⟩

theorem deep (h : Nat) (r : Fin (L+1)) : h ≤ ((C.groups R k i h).profile r).keep i := by
  cases r using Fin.cases
  · simp [groups,rowsOf,entire]
  · simp [groups,rowsOf,C.active]

def classifier (h : Nat) : Classifier (C.groups R k i h).part where
  run _ t :=
    let found := C.search R k i t
    ⟨Wallet.label found.value,found.steps + 4⟩
  correct _ _ := rfl

theorem within (h : Nat) : (C.classifier R k i h).Within (searchBound m q L + 4) :=
  fun _ t len views ↦ Nat.add_le_add_right (C.search_steps R k i t len views) 4

def cleared : Prop :=
  (∃ a, C.Good R k i t a) ∨ (entire m q).OutsideWallet t.log k

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Game.run (Source.game (Data.derived D f)) B k w (x,y)

theorem admitted (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h) :
    C.cleared R k i (Public.visible (Y)) ↔
    let G := C.groups R k i h
    (G.profile (G.part i (Public.visible (Y)))).Admitted hh k (Public.visible (Y))
      (HeaderLog.equalities (table x)) := by
  let tr := Public.visible (Y)
  change C.cleared R k i tr ↔
    (rowsOf h (Fin.cases (entire m q) (C.mask i) (Wallet.label (C.search R k i tr).value))).Admitted
      hh k tr _
  cases eq : (C.search R k i tr).value with
  | none =>
    have no : ¬ ∃ a, C.Good R k i tr a := by
      rw [← search_iff,eq]
      simp
    rw [cleared,or_iff_right no]
    exact (Profile.entire_admitted hh k K e f x y w B limit room).symm
  | some a =>
    have hit := C.found R k i tr eq
    exact iff_of_true (.inl ⟨a,hit⟩)
      (Profile.rowsOf_admitted hh k K e f x y w B limit room (C.mask i a) hit.2.1 hit.2.2)

end Board

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased
