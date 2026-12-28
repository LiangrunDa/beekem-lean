module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSharedFirst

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

namespace Branch

variable {d : Nat} {g : Request m q} {a : Axis m q} {v : Bool}
    {live : Event m → Prop} {p : Event m} {M : ArrayAt m q}

namespace Cells

variable {r s : Event m} {f : Axis m q → Prop}

namespace Local

abbrev Coord (m q : Nat) := User m × Slot q
abbrev Trail (m q d : Nat) := Fin d → Coord m q

def nodes (m q : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => (m+1)*(q+1) * nodes m q d + 1

def leaves (m q d : Nat) := ((m+1)*(q+1))^d

theorem count (m q d : Nat) : Fintype.card (Trail m q d) = leaves m q d := by
  simp [Trail,Coord,leaves,User,Slot]

open Classical in
theorem size (A : Coord m q → Finset (Table m q)) (B : Table m q)
    (each : ∀ a, (A a).card ≤ nodes m q d) :
    (insert B (univ.biUnion A)).card ≤ nodes m q (d+1) := by
  classical
  rw [nodes]
  refine (card_insert_le ..).trans (Nat.add_le_add_right ?_ 1)
  apply card_biUnion_le.trans
  refine (sum_le_sum fun a _ ↦ each a).trans_eq ?_
  simp [Coord,User,Slot]

variable {e : Coord m q → Trail m q d → Event m}

def piece (i : Slot q) (M : ArrayAt m q) (k : Nat) (f : Axis m q → Prop)
    (e : Coord m q → Trail m q d → Event m) (w : Trail m q (d+1)) : Event m :=
  fun t ↦ First (test i M k f) (i,w 0) t ∧ e (w 0) (Fin.tail w) t

theorem merge (up : Upward live)
    (small : ∀ a : Coord m q, Small q k live (child (focus i) k p (i,a) (opp M (i,a))) (e a)) :
    Small q k live p (piece i M k f e) where
  unique := by
    intro t l r hl hr
    have eq : l 0 = r 0 := congrArg Prod.snd (unique_first hl.1 hr.1)
    have h := hl.2
    rw [eq] at h
    have same := (small _).unique t _ _ h hr.2
    funext j
    exact Fin.cases eq (fun a ↦ congrFun same a) j
  box w := (first_box ..).and ((small _).box _)
  low w := by
    refine fun large ↦ (small (w 0)).low (Fin.tail w) (up ?_ large)
    rintro t ⟨hp,first,yes⟩
    exact ⟨⟨hp,rfl,first.1.2⟩,yes⟩

end Local

end Cells

end Branch

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
