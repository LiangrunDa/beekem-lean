module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPivotTrial

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

namespace Personal

open LayerCuts (cut cuts mem_cuts)
variable {s H U V : Finset (User m)} {B C : Table m q} {w : Nat}

def Expensive (D : Fin N → Table m q) (R w k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  ∀ (a b : Fin N) (s H : Finset (User m)), s.card ≤ R →
    Disjoint (bad (D a) s H k i t) (bad (D b) s H k i t) → w < cost (D a) (D b) s H k i t

def mixed (s : Finset (User m)) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  (payers k i t ∩ keepers i t) \ s

def price (s : Finset (User m)) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  let H := mixed s k i t
  Separator.fee H (other s H k i t) *
    Separator.fee (payers k i t \ (s ∪ H)) (keepers i t \ (s ∪ H)) *
      ∏ x ∈ H, ((reads k i t x).card+2) * ((reads k i t x).card+1)

theorem partition :
    Disjoint (payers k i t \ (s ∪ mixed s k i t)) (keepers i t \ (s ∪ mixed s k i t)) := by
  refine disjoint_left.mpr fun x mem hit ↦ ?_
  obtain ⟨p,ne⟩ := mem_sdiff.mp mem
  exact ne (mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨p,(mem_sdiff.mp hit).1⟩,
    fun yes ↦ ne (mem_union_left _ yes)⟩))

theorem price_eq :
    cost (fun _ _ ↦ true) (fun _ _ ↦ false) s (mixed s k i t) k i t = price s k i t := by
  simp only [cost,bad,all_skip,all_read,price,bill]
  exact congrArg (_ * ·) (prod_congr rfl fun x hx ↦ charge_eq (mem_inter.mp (mem_sdiff.mp hx).1).2)

variable {L : Nat}

theorem Expensive.price_lt (high : Expensive (stock m q L) R w k i t) (few : s.card ≤ R) :
    w < price s k i t := by
  have h := high 0 (Fin.succ 0) s (mixed s k i t) few
  rw [stock_top,stock_bot,price_eq] at h
  exact h (by rw [bad,bad,all_skip,all_read]; exact partition)

end Personal

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
