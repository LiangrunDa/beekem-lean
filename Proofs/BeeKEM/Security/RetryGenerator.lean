module

public import Proofs.BeeKEM.Security.RetryTransfer
public import Proofs.BeeKEM.Security.LotterySharingFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M u a r w : Nat}

open Neighborhood (Coord value)
open CoveringArray (Agrees)

structure Generator (m q L w : Nat) where
  build : Slot q → Fin L → (Fin w → Bool) → Mask m q
  active : ∀ i j x, (build i j x).row i = true
  fallback : Fin L

def bits (w : Nat) : Fin (2^w) ≃ (Fin w → Bool) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv)

namespace Generator

variable (G : Generator m q L w) (i : Slot q) (k : Nat) (t : Transcript (User m))

def menu : Menu m q (L * 2^w) where
  mask j r :=
    let z := finProdFinEquiv.symm r
    G.build j z.1 (bits w z.2)
  active _ _ := G.active _ _ _
  fallback := finProdFinEquiv (G.fallback,⟨0,by positivity⟩)

def Supports (d : Nat) : Prop :=
  ∃ j s v, s.card ≤ d ∧
    ∀ x, Agrees s v x → Scan.walletRule k i (G.build i j x) t.dag t.log = true

theorem dense (ok : G.Supports i k t d) :
    Dense (L * 2^d) (check G.menu k t i) := by
  obtain ⟨j,s,v,small,good⟩ := ok
  have bound : (CoveringArray.good s v).card ≤ (hits (check G.menu k t i)).card := by
    let ix := fun x ↦ finProdFinEquiv (j,(bits w).symm x)
    apply Finset.card_le_card_of_injOn ix
    · intro x hx
      have hit := good x (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      simpa only [ix,check,menu,Equiv.symm_apply_apply,Equiv.apply_symm_apply] using hit
    · intro x _ y _ eq
      exact (bits w).symm.injective (Prod.mk.inj (finProdFinEquiv.injective eq)).2
  unfold Dense
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have low := CoveringArray.lower s v small
  rw [Fintype.card_fin] at low
  exact low.trans (Nat.mul_le_mul_left _ bound)

theorem rich (ok : ∀ j : Slot q, Screen.Accept k j.val t → G.Supports j k t d) :
    Rich G.menu k t (L * 2^d) :=
  fun j sc ↦ G.dense j k t (ok j sc)

end Generator

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry
