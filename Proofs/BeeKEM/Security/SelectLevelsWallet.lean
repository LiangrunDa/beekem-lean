module

public import Proofs.BeeKEM.Security.SelectLevelsRowsOf

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Wallet

open Lottery.Retry.Compile (seek seek_value seek_iff seek_steps seekBound seek_poly)
open Select.Meter (Classifier)
open Profile (entire rowsOf)

variable {L : Nat} (C : Menu m q L) (k : Nat) (i : Slot q)

def label (j : Option (Fin L)) : Fin (L+1) := (j.map Fin.succ).getD 0

def groups (h : Nat) : Groups m q (L+1) :=
  ⟨fun _ t ↦ label (seek C k i t).value,
    fun r ↦ rowsOf h (Fin.cases (entire m q) (C.mask i) r)⟩

theorem deep (h : Nat) (r : Fin (L+1)) : h ≤ ((groups C k i h).profile r).keep i := by
  cases r using Fin.cases
  · simp [groups,rowsOf,entire]
  · simp [groups,rowsOf,C.active]

def classifier (h : Nat) : Classifier (groups C k i h).part where
  run _ t :=
    let found := seek C k i t
    ⟨label found.value, found.steps + 4⟩
  correct _ _ := rfl

theorem within (h : Nat) : (classifier C k i h).Within (seekBound m q L + 4) :=
  fun _ t len views ↦ Nat.add_le_add_right (seek_steps C k i t len views) 4

def Cleared (t : Transcript (User m)) : Prop :=
  C.CoversWallet k i t ∨ (entire m q).OutsideWallet t.log k

def rejected (t : Transcript (User m)) : Prop := Screen.Accept k i.val t ∧ ¬ Cleared C k i t

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "T" => Game.run (Source.game (Data.derived D f)) B k w (x,y)

variable (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
include limit room

theorem cleared_iff :
    Cleared C k i (Public.visible (T)) ↔
    let G := groups C k i h
    (G.profile (G.part i (Public.visible (T)))).Admitted hh k (Public.visible (T))
      (HeaderLog.equalities (table x)) := by
  let t := Public.visible (T)
  change Cleared C k i t ↔
    (rowsOf h (Fin.cases (entire m q) (C.mask i) (label (seek C k i t).value))).Admitted hh k t _
  cases eq : (seek C k i t).value with
  | none =>
    have no : ¬ C.CoversWallet k i t := by
      rw [← seek_iff,eq]
      simp
    rw [Cleared,or_iff_right no]
    exact (Profile.entire_admitted hh k K e f x y w B limit room).symm
  | some r =>
    rw [seek_value] at eq
    have hit := List.find?_some eq
    obtain ⟨on,free⟩ := Scan.walletRule_iff.mp hit
    exact iff_of_true (.inl ⟨r,on,free⟩)
      (Profile.rowsOf_admitted hh k K e f x y w B limit room (C.mask i r) on free)

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
