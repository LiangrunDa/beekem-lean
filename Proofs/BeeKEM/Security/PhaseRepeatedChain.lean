module

public import Proofs.BeeKEM.Security.PhaseRepeatedFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

def chain (r : Nat) : Nat → Bool → Rounds
  | 0,v => .done v
  | j+1,v => .again (if v then r+1 else r) (chain r j)

theorem chain_cost (r d : Nat) :
    max (chain r d false).cost (chain r d true).cost = d * (r+4) := by
  induction d with
  | zero => simp [chain,Rounds.cost]
  | succ d ih =>
    simp only [chain,Rounds.cost,ih,Bool.false_eq_true,↓reduceIte,Nat.succ_mul]
    omega

theorem chain_budget (l r d : Nat) :
    budget l (chain r d) = prefixCost l + d*(r+4) := by
  rw [budget,chain_cost]

theorem chain_poly {l r d : Nat → Nat} (pl : PolyBound l) (pr : PolyBound r)
    (pd : PolyBound d) : PolyBound (fun z ↦ budget (l z) (chain (r z) (d z))) := by
  have upper : PolyBound (fun z ↦ Growing.cost (l z) 0 + d z*(r z+4)) :=
    (Growing.cost_poly pl (PolyBound.const 0)).add (pd.mul (pr.add (PolyBound.const 4)))
  obtain ⟨c,start,all⟩ := upper
  refine ⟨c,start,fun z large ↦ le_trans ?_ (all z large)⟩
  dsimp only
  rw [chain_budget]
  apply Nat.add_le_add_right
  unfold prefixCost Growing.cost
  omega

theorem chain_length [DecidableEq U] (I : Public.Inputs U P) (out : Public.Root U P → Bits (n+1))
    (t : Nat → Bits (n+1)) (w : Nat → Bool) (a : U) (g : Public.Group U P) (d j : Nat)
    (v : Bool) : (resolve I out t w a (chain r d v) g j).1.length = d := by
  induction d generalizing g j v with
  | zero => rfl
  | succ d ih => simp only [chain,resolve,List.length_cons,ih]

theorem chain_available (r d : Nat) (ok : k ≤ r) (v : Bool) : Enough k (chain r d v) := by
  induction d generalizing v with
  | zero => trivial
  | succ d ih =>
    rw [chain,Enough]
    exact ⟨by split <;> omega,ih⟩

variable (t : Nat → Bits (n+1))

theorem path_length (d j : Nat) (v : Bool) : (read (chain r d v) j t).1.length = d := by
  induction d generalizing j v with
  | zero => rfl
  | succ d ih => simp only [chain,read,List.length_cons,ih]

theorem last_bit (d j : Nat) (v : Bool) :
    (read (chain r (d+1) v) j t).2 = t (j+d) 0 := by
  induction d generalizing j v with
  | zero => rfl
  | succ d ih =>
    rw [chain,read]
    exact (ih (j+1) (t j 0)).trans (by rw [show j+1+d = j+(d+1) by omega])

theorem waits (k r d j : Nat) (v : Bool) :
    (∀ u ∈ (read (chain r (d+1) v) j t).1, 0 < k ∧ k ≤ u) ↔
    0 < k ∧ k ≤ r+1 ∧ (r < k → v = true ∧ ∀ i < d, t (j+i) 0 = true) := by
  induction d generalizing j v with
  | zero =>
    rw [chain,read,chain,read]
    cases v <;> simp
    omega
  | succ d ih =>
    rw [chain,read]
    change (∀ u ∈ (if v then r+1 else r) :: (read (chain r (d+1) (t j 0)) (j+1) t).1,
      0 < k ∧ k ≤ u) ↔ _
    rw [List.forall_mem_cons,ih]
    constructor
    · rintro ⟨⟨pos,bound⟩,_,cap,later⟩
      refine ⟨pos,cap,fun large ↦ ⟨?_,?_⟩⟩
      · split at bound
        · assumption
        omega
      · intro i lt
        cases i with
        | zero => exact (later large).1
        | succ i =>
          rw [show j+(i+1) = j+1+i by omega]
          exact (later large).2 i (by omega)
    · rintro ⟨pos,cap,tall⟩
      refine ⟨⟨pos,?_⟩,pos,cap,?_⟩
      · by_cases big : r < k
        · rwa [ite_eq_left (tall big).1]
        split <;> omega
      · intro big
        refine ⟨(tall big).2 0 (Nat.succ_pos _),?_⟩
        intro i lt
        rw [show j+1+i = j+(i+1) by omega]
        exact (tall big).2 _ (Nat.succ_lt_succ lt)

end Cycles
end Proofs.BeeKEM.Security.Live.Phase
