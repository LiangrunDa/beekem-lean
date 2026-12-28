module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedEarly

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Neighborhood (Coord)
open AncestorCheck (clash)
open Finset

variable {i j : Slot q} {t : Transcript (User m)} {x : User m} {s : View}

def coord (x : User m) : Option (Slot q) → Coord m q
  | none => .inl x
  | some j => .inr j

def key (hh : 0 < h) (seed : Draw P m q h) : Coord m q → P.PK
  | .inl x => table seed (init x)
  | .inr j => table seed (focus j ⟨0,hh⟩)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (seed : Draw P m q h)
    {p : P.PK}

local notation "D" => generate m q h hh K e

theorem rotation (x : User m) (d : Nat) :
    ((D).tape seed x d).key 0 = key hh seed (.inr (Repeated.slot q d)) := by
  simp only [generate,tape,dite_eq_left hh,key]

theorem row (x : User m) (j : Slot q) :
    ((D).tape seed x (j.val+1)).key 0 = key hh seed (.inr j) := by
  rw [rotation,slot_number]

theorem early_coord :
    Early D seed (i.val+1) k t.log x s p ↔
      ∃ a, clash (Profile.through m h i) t k x s a ∧ p = key hh seed (coord x a) := by
  constructor
  · rintro (⟨short,init⟩|⟨d,seen,up,short,pos,le,eq⟩)
    · exact ⟨none,⟨rfl,short⟩,init⟩
    cases d with
    | zero => contradiction
    | succ d =>
      let j : Slot q := ⟨d,lt_of_le_of_lt (Nat.le_of_succ_le_succ le) i.isLt⟩
      have prior : j ≤ i := Nat.le_of_succ_le_succ le
      have on : (Profile.through m h i).leaves.row j = true := by
        simp [Profile.leaves,Profile.through,prior,hh]
      exact ⟨some j,⟨⟨on,seen,up⟩,short⟩,eq.trans (row hh K e seed x j)⟩
  rintro ⟨_|j,bad,eq⟩
  · exact .inl ⟨bad.2,eq⟩
  obtain ⟨⟨on,seen,up⟩,short⟩ := bad
  have prior : j ≤ i := Profile.through_le (of_decide_eq_true on)
  exact .inr ⟨j.val+1,seen,up,short,Nat.succ_pos _,Nat.succ_le_succ prior,
    eq.trans (row hh K e seed x j).symm⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
