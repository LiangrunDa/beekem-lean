module

public import Proofs.BeeKEMVariants.D1.Probe.Costs

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

open Finset
variable {d k s q L : ℕ} {A V : Type}
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalShared ProbeLimit

variable {B c u w : ℕ} {X : Type} [Fintype A] [Fintype V] [DecidableEq A]

variable {Z : Type} [Fintype Z] [Nonempty Z]

theorem random_fraction
    (big : scale (q+1) u w c ≤ B)
    (size : Fintype.card A * Fintype.card V ≤ 2 ^ w * rows B (q+1) ^ c)
    (m : Z → Machine (B^4) (6*(q+1)+3) A V X)
    {goal : Test (B^4) (6*(q+1)+3)}
    (truth : ∀ y f b, goal y f b ↔ matchesAt y f b)
    (all : ∀ z, (m z).Executes (fun _ ↦ True) (fun _ ↦ True) goal) :
    (∑ z, ∑ y, (below (m z) (B^4*u) q y).card)*B^6 <
      Fintype.card Z * (2^(B^4)*(B^4)^(6*(q+1)+3)) := by
  rw [sum_mul]
  have h (z : Z) (_ : z ∈ univ) := machine_fraction big size truth (all z)
  simpa only [sum_const,nsmul_eq_mul,card_univ,Nat.cast_id]
    using sum_lt_sum_of_nonempty univ_nonempty h

open D1LocalReady

theorem on_ledger
    (big : scale (q+1) u w c ≤ B)
    (size : Fintype.card A * Fintype.card V ≤ 2 ^ w * rows B (q+1) ^ c)
    (m : Z → Machine (B^4) (6*(q+1)+3) A V X)
    (all : ∀ z, (m z).Executes (fun _ ↦ True) (fun _ ↦ True)
      (query (B^4) (6*(q+1)+3))) :
    let d := B^4
    let k := 6*(q+1)+3
    (∀ (y : Bits d) (f : Row d k),
      let qs := build d k ++ privateSteps d k y ++ [lookup d k f (labels y f)]
      Accepted (Ledger.init (population d k).root) qs ∧
      qs.length ≤ 3+13*d+(13+k)*rows B (q+1) ∧
      (execute (population d k) qs).hist.seen.card = 1+8*d+7*rows B (q+1) ∧
      (∀ init, List.IsPrefix init qs → Small (execute (population d k) init).hist)) ∧
    (∑ z, ∑ y, (below (m z) (d*u) q y).card)*B^6 <
      Fintype.card Z * (2^d*d^k) := by

  have large : 10 * (q+1+1) ≤ B := by unfold scale at big;omega
  have pos : 0 < B^4 := Nat.pow_pos (by omega)
  intro d k
  refine ⟨?_,random_fraction big size m (query_iff d k) all⟩
  intro y f
  have cols : columns d k = rows B (q+1) :=
    max_eq_right (Nat.pow_pos (by unfold d;omega))
  have t := counts d k y f (labels y f)
  rw [← cols]
  exact ⟨(accepts_iff ..).mpr (positive y f),t.2.1,t.2.2.1,t.2.2.2⟩

end BeeKEMVariants.Dynamic.Probe
