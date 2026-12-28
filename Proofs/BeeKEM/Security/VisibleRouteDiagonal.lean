module

public import Proofs.BeeKEM.Security.VisibleRouteTests

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet

open scoped ENNReal

theorem diagonal (r : Nat → Nat) (f : Nat → ℝ≥0∞)
    (low : ∀ d : Nat, Negligible fun z ↦ if r z ≤ d then f z else 0)
    (high : ∀ R : Nat → Nat, Growing R →
      Negligible fun z ↦ if R z ≤ r z then f z else 0) : Negligible f := by
  obtain ⟨R,grow,small⟩ := Family.slow_limit
    (fun d z _ ↦ if r z ≤ d then f z else 0)
    (fun d ↦ ⟨_,low d,fun _ _ _ ↦ le_rfl⟩)
  have first := small.schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)
  refine (first.add (high R grow)).mono fun z ↦ ?_
  rcases le_total (r z) (R z) with le|le
  · rw [ite_eq_left le]
    exact le_add_right le_rfl
  rw [ite_eq_left le]
  exact le_add_left le_rfl

open VisibleRoute.Prefix (chain)

theorem shells {q : Nat → Nat} (pq : PolyBound q) (F : Nat → Nat → Nat → ℝ)
    (shift : ∀ z a, F z a (2*a+1) = F z (a+1) 0)
    (small : ∀ (a : ∀ z, Fin (q z + 2)) (j : ∀ z, Fin (2*(a z).val+1)),
      Negligible fun z ↦ ENNReal.ofReal |F z (a z).val ((j z).val+1) - F z (a z).val (j z).val|) :
    Negligible fun z ↦ ENNReal.ofReal |F z (q z+2) 0 - F z 0 0| := by
  have outer := pq.add (PolyBound.const 2)
  refine chain (f := fun z a ↦ F z a 0) outer (fun _ ↦ Nat.succ_pos _) ?_
  intro a
  have index : PolyBound (fun z ↦ (a z).val) := by
    obtain ⟨d,N,bound⟩ := outer
    exact ⟨d,N,fun z hz ↦ (a z).isLt.le.trans (bound z hz)⟩
  have inner := ((PolyBound.const 2).mul index).add (PolyBound.const 1)
  simpa only [shift] using
    chain (f := fun z ↦ F z (a z).val) inner (fun _ ↦ Nat.succ_pos _) (small a)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet
