module

public import Proofs.BeeKEM.Security.PhaseRepeatedChain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

def signal (t : Nat → Bits (n+1)) : Nat → Bool
  | 0 => t 0 0 ^^ t 1 0
  | i+1 => t (2+i) 0

def pattern (v : Nat → Bool) (b : Bool) : Nat → Bool
  | 0 => b
  | 1 => b ^^ v 0
  | i+2 => v (i+1)

theorem signal_prefix (t : Nat → Bits (n+1)) (v : Nat → Bool) (d : Nat) :
    (∀ j < d+1, signal t j = v j) ↔ ∃ b, ∀ i < d+2, t i 0 = pattern v b i := by
  constructor
  · intro ok
    refine ⟨t 0 0,?_⟩
    rintro (_|_|i) hi
    · rfl
    · rw [pattern, ← ok 0 (Nat.succ_pos _), signal]
      cases t 0 0 <;> cases t 1 0 <;> rfl
    · simpa only [signal,pattern,show 2+i=i+2 by omega] using ok (i+1) (by omega)
  · rintro ⟨b,ok⟩ (_|j) hj
    · rw [signal, ok _ (by omega), ok 1 (by omega), pattern, pattern]
      cases b <;> cases v 0 <;> rfl
    · rw [signal,show 2+j=j+2 by omega,ok _ (by omega),pattern]

theorem counted_iff (t : Nat → Bits (n+1)) (k r d : Nat) :
    counted k (ideal (chain r (d+1)) t) ↔
      0 < k ∧ k ≤ r+1 ∧ (r < k → signal t 0 = true ∧ ∀ i < d, signal t (i+1) = true) ∧
      signal t (d+1) = true := by
  rw [counted,ideal,waits,last_bit]
  simp only [signal,and_assoc]

theorem short (t : Nat → Bits (n+1)) (d : Nat) (hk : 0 < k ∧ k ≤ r) :
    counted k (ideal (chain r (d+1)) t) ↔ t (2+d) 0 = true := by
  simp [counted_iff,hk.1, Nat.le_succ_of_le hk.2, Nat.not_lt.mpr hk.2,signal]

theorem critical (t : Nat → Bits (n+1)) (r d : Nat) :
    counted (r+1) (ideal (chain r (d+1)) t) ↔ ∀ j < d+2, signal t j = true := by
  simp only [counted_iff, Nat.succ_pos, le_refl, Nat.lt_succ_self, true_implies, true_and]
  constructor
  · rintro ⟨⟨first,rest⟩,last⟩ (_|j) hj
    · exact first
    by_cases h : j = d
    · exact h.symm ▸ last
    exact rest j (by omega)
  · exact fun ok ↦ ⟨⟨ok _ (by omega),fun j hj ↦ ok _ (by omega)⟩,ok _ (by omega)⟩

theorem outside (t : Nat → Bits (n+1)) (d : Nat) (hk : k = 0 ∨ r+1 < k) :
    ¬ counted k (ideal (chain r (d+1)) t) := by
  rw [counted_iff]
  rintro ⟨pos,bound,_⟩
  omega

end Cycles
end Proofs.BeeKEM.Security.Live.Phase
