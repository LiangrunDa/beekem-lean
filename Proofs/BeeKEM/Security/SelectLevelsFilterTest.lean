module

public import Proofs.BeeKEM.Security.SelectLevelsFilterBook

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Finset
open Reserve (Covers Protects Policy skip tip)

open Cost (scanBound scan_poly)

variable {r L : Nat}

def index (M : Mask q) : Fin (q+2) :=
  ⟨M.card,Nat.lt_succ_of_le (le_trans (card_le_univ _) (by simp [Slot]))⟩

def flags (q L : Nat) (a b : Fin (q+2)) : Bool :=
  decide ((a.val+b.val).choose a.val ≤ L)

def firstHit (B : Fin r → Mask q) (a : Fin r) (X Y : Mask q) : Bool :=
  decide (X ⊆ B a ∧ Disjoint Y (B a) ∧
    ∀ b < a, ¬ (X ⊆ B b ∧ Disjoint Y (B b)))

def scans (size : Nat) :=
  scanBound size (scanBound size (scanBound size (scanBound size
    (scanBound size (scanBound size 128)))))

def overhead (m q r : Nat) := scans (m+q+r+8)

noncomputable def fee (m q L : Nat) := Cost.checkBound (q+1) (q+1) + overhead m q (count q L)

def evaluate (i : Slot q) (k : Nat) (B : Fin r → Mask q) (a : Fin r)
    (allow : Fin (q+2) → Fin (q+2) → Bool) : EndFilter.Test (User m) := fun t ↦
  let ok := Cost.check t.dag k t.log
  let mark := t.log.any (Screen.challengeAt (i.val+1)) && t.log.any (Screen.updateAt (i.val+1))
  let X := bar i t
  let Y := need k i t
  ⟨ok.value && mark && allow (index X) (index Y) && firstHit B a X Y,
    ok.steps + overhead m q r⟩

noncomputable def test (i : Slot q) (k : Nat) (a : Fin (count q L)) : EndFilter.Test (User m) :=
  evaluate i k (book q L) a (flags q L)

theorem allow_iff (X Y : Mask q) : flags q L (index X) (index Y) = true ↔
    Separator.fee X Y ≤ L := decide_eq_true_iff

theorem first_iff (B : Fin r → Mask q) (a : Fin r) (X Y : Mask q) :
    firstHit B a X Y = true ↔ X ⊆ B a ∧ Disjoint Y (B a) ∧
      ∀ b < a, ¬ (X ⊆ B b ∧ Disjoint Y (B b)) := decide_eq_true_iff

theorem tested (i : Slot q) (k : Nat) (a : Fin (count q L)) (t : Transcript (User m)) :
    (EndFilter.accept (test i k a) t).guess = true ↔ Assigned k i a t := by
  have X : bar i (Public.visible t) = bar i t := rfl
  have Y : need k i (Public.visible t) = need k i t := by
    have eq : want (q := q) (Public.visible t) k = want t k := by
      funext j u; cases u <;> rfl
    simp only [need,eq]; rfl
  simp only [EndFilter.accept,test,evaluate,X,Y]
  simp only [Bool.and_eq_true,Cost.check_iff,allow_iff,first_iff,
    Assigned,Light,First,Fits,price,Screen.Accept,Game.Accept,← Screen.marked_iff,Public.visible]
  tauto

theorem priced (i : Slot q) (k : Nat) (a : Fin (count q L)) :
    EndFilter.priced (test (m := m) i k a) (q+1) (fee m q L) := by
  intro t len views
  exact Nat.add_le_add_right (Cost.check_steps len views) _

theorem fee_poly {m q L : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L) :
    PolyBound (fun z ↦ fee (m z) (q z) (L z)) := by
  have p := ((pm.add pq).add (count_poly pq pL)).add (PolyBound.const 8)
  have s := pq.add (PolyBound.const 1)
  exact (Cost.check_poly s s).add (scan_poly p (scan_poly p (scan_poly p
    (scan_poly p (scan_poly p (scan_poly p (PolyBound.const 128)))))))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook
