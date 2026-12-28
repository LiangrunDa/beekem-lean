module

public import Proofs.BeeKEM.Security.SelectLevelsReserveSim

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (g : DAG) (c : Nat) (x : U)

def seen : Query U → Nat
  | .update y i => if x = y ∧ i ∈ g.atEvent c then i else 0
  | _ => 0

def read : List (Query U) → Nat
  | [] => 0
  | r :: l => max (seen g c x r) (read l)

theorem read_le (qs : List (Query U)) (b : Nat) :
    read g c x qs ≤ b ↔ ∀ i ∈ g.atEvent c, Query.update x i ∈ qs → i ≤ b := by
  induction qs with
  | nil => simp only [read,Nat.zero_le,List.not_mem_nil,false_implies,implies_true]
  | cons r l ih =>
    rw [read,max_le_iff,ih]
    constructor
    · rintro ⟨one,many⟩ i mem up
      rcases List.mem_cons.mp up with rfl|old
      · simpa [seen,mem] using one
      exact many i mem old
    intro all
    refine ⟨?_,fun i mem h ↦ all i mem (List.mem_cons_of_mem _ h)⟩
    cases r with
    | update y i =>
      rw [seen]
      split
      · rename_i yes
        obtain ⟨rfl,mem⟩ := yes
        exact all i mem List.mem_cons_self
      exact Nat.zero_le _
    | _ => exact Nat.zero_le _

theorem read_eq (qs : List (Query U)) : read g c x qs = tip g qs c x := by
  apply le_antisymm
  · exact (read_le g c x qs _).mpr fun _ h up ↦ le_tip h up
  rw [tip_eq]
  apply Finset.sup_le
  intro i hi
  obtain ⟨mem,up⟩ := mem_rotations.mp hi
  exact (read_le g c x qs _).mp le_rfl i mem up

open Cost (scanBound scan_poly)

def overhead (m q : Nat) :=
  scanBound (m+1) (scanBound q 24 + 6) + scanBound q 16 + 12

def fee (m q : Nat) := Cost.checkBound q q + overhead m q

def test (d : User m → Nat) (k i : Nat) : EndFilter.Test (User m) := fun t ↦
  let ok := Cost.check t.dag k t.log
  let mark := t.log.any (Screen.challengeAt (i+1)) && t.log.any (Screen.updateAt (i+1))
  let same := decide (∀ x, read t.dag (i+1) x t.log = d x)
  ⟨ok.value && mark && same,ok.steps + overhead m t.log.length⟩

theorem tested (d : User m → Nat) (k i : Nat) (t : Transcript (User m)) :
    (EndFilter.accept (test d k i) t).guess = true ↔ Scored d k i t := by
  simp only [EndFilter.accept,Public.visible,test,Bool.and_eq_true,Cost.check_iff,read_eq,
    decide_eq_true_eq,Scored,Screen.Accept,Game.Accept,← Screen.marked_iff,funext_iff]
  tauto

theorem priced (d : User m → Nat) (k i q : Nat) :
    EndFilter.priced (test d k i) q (fee m q) := by
  intro t len views
  exact Nat.add_le_add (Cost.check_steps len views)
    (Nat.add_le_add_right (Nat.add_le_add
      (Cost.scan_mono le_rfl (Nat.add_le_add_right (Cost.scan_mono len le_rfl) _))
      (Cost.scan_mono len le_rfl)) _)

theorem fee_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ fee (m z) (q z)) :=
  (Cost.check_poly pq pq).add (((scan_poly (pm.add (PolyBound.const 1))
    ((scan_poly pq (PolyBound.const 24)).add (PolyBound.const 6))).add
      (scan_poly pq (PolyBound.const 16))).add (PolyBound.const 12))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
