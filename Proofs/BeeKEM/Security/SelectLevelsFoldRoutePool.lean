module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRoutePattern

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Assignment

open RunBook.Repair (charge units wrong expense fits)
open Online.Adaptive (Policy Reader)

variable {R L k w : Nat} {b : User m} {α : Type}

structure Pool (m n : Nat) where
  samples : Type
  finite : Fintype samples
  live : Nonempty samples
  draw : samples → Route m n

attribute [instance] Pool.finite Pool.live

namespace Pool

variable (D : Pool m n)

def accepted (p : Pattern m n R) : Finset D.samples :=
  univ.filter fun a ↦ valid p (D.draw a)

theorem mem_accepted {a : D.samples} {p : Pattern m n R} :
    a ∈ D.accepted p ↔ valid p (D.draw a) := by
  simp only [accepted,mem_filter,mem_univ,true_and]

def Dense (L : Nat) (p : Pattern m n R) :=
  Fintype.card D.samples ≤ L * (D.accepted p).card

def width (m n R L : Nat) := (L+1) * bits m n R

theorem simultaneous (R L : Nat) :
    ∃ v : Fin (width m n R L) → Route m n,
      ∀ p : Pattern m n R, D.Dense (L+1) p → ∃ j, valid p (v j) := by
  classical
  let T := {p : Pattern m n R // D.Dense (L+1) p}
  have le : Fintype.card T < 2^bits m n R :=
    (Fintype.card_le_of_injective (Subtype.val : T → Pattern m n R)
      Subtype.val_injective).trans_lt (few m n R)
  obtain ⟨v,ok⟩ := Biased.hit_all (fun t : T ↦ D.accepted t.val)
    (B := L+1) (fun t ↦ t.property) (Nat.succ_pos _) le
  refine ⟨fun j ↦ D.draw (v j),fun p dense ↦ ?_⟩
  obtain ⟨j,mem⟩ := ok ⟨p,dense⟩
  exact ⟨j,(D.mem_accepted).mp mem⟩

noncomputable def book (R L : Nat) := (D.simultaneous R L).choose

theorem covers {p : Pattern m n R} (yes : D.Dense (L+1) p) :
    ∃ j, valid p (D.book R L j) := (D.simultaneous R L).choose_spec p yes

theorem width_poly {m n L : Nat → Nat}
    (pm : PolyBound m) (pn : PolyBound n) (pl : PolyBound L) (R : Nat) :
    PolyBound fun z ↦ width (m z) (n z) R (L z) :=
  (pl.add (PolyBound.const 1)).mul (bits_poly pm pn R)

def uniform (m n : Nat) (pos : 0 < n) : Pool m n where
  samples := Route m n
  finite := inferInstance
  live := ⟨fun _ ↦ ⟨0,pos⟩⟩
  draw := id

end Pool

end Assignment

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
