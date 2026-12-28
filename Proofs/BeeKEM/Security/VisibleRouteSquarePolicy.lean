module

public import Proofs.BeeKEM.Security.VisibleRouteSquareEnds
public import Proofs.BeeKEM.Security.VisibleRouteNarrowFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet

open Pinned (Schedule)

variable {m q a j : Nat → Nat} {d : Nat}

def squares (m : Nat → Nat) (pq : PolyBound q) (w : Schedule q) (a j : Nat → Nat) :
    Policy m where
  plan z := VisibleRoute.Square.plan (User (m z)) (w.win z) (a z) (j z)
  cheap := by
    refine ⟨_,pq.add (PolyBound.const 8),?_⟩
    intro z r x
    refine ⟨Nat.le_add_left _ _,?_⟩
    exact (min_le_left _ _).trans ((w.cap z).trans (Nat.add_le_add_left (by decide) _))

def shorter (w : Schedule q) (a : Nat → Nat) : Schedule q where
  win z := min (a z+1) (w.win z)
  pos z := le_min (Nat.succ_pos _) (w.pos z)
  cap z := (min_le_right _ _).trans (w.cap z)

theorem square_fits (pq : PolyBound q) (w : Schedule q) (bound : ∀ z, a z ≤ d)
    (steps : ∀ z, j z ≤ 2*a z+1) (z : Nat) :
    VisibleRoute.Narrow.Fits ((shorter w a).win z) (w.win z) ((d+1)^2)
      ((squares m pq w a j).plan z) := by
  refine ⟨(shorter w a).pos z,min_le_right _ _,
    fun r _ ↦ (min_le_left _ _).trans (VisibleRoute.Square.le _ _ _ _ (steps z)),
    Finset.range (a z+1),?_,fun r _ ↦ VisibleRoute.Square.early _ _ _ _⟩
  rw [Finset.card_range,sq]
  exact Nat.mul_le_mul (Nat.succ_le_succ (bound z))
    ((min_le_left _ _).trans (Nat.succ_le_succ (bound z)))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet
