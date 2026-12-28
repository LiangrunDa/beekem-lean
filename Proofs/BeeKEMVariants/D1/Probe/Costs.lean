module

public import Proofs.BeeKEMVariants.D1.Probe.Rare
public import Proofs.BeeKEMVariants.D1.Probe.Witness

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

open Finset
variable {d k s q L : ℕ} {A V : Type}
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalShared ProbeLimit

variable {B c u w : ℕ} {X : Type} [Fintype A] [Fintype V] [DecidableEq A]

omit [Fintype V] in
theorem represented {m : Machine d k A V X} {goal : Test d k}
    (truth : ∀ y f b, goal y f b ↔ matchesAt y f b)
    (all : m.Executes (fun _ ↦ True) (fun _ ↦ True) goal) :
    ∃ t : Layout d k (Fintype.card A) (Fintype.card A) A V,
      ∀ y f s q, ¬ Costs m s q y f →
        (t.writes y).card ≤ s ∧ (t.reads y f).card ≤ q := by
  have h := all.account (s:=Fintype.card A) (q:=Fintype.card A)
    (fun _ _ _ _ _ ↦ card_le_univ _) (fun _ _ _ _ _ ↦ card_le_univ _)
  refine ⟨h.layout truth,?_⟩
  intro y f s q no
  have load := (h y).choose_spec.choose_spec
  have test := (load.2.2 f (labels y f)).choose_spec
  have yes := test.2.1.mpr ((truth ..).mpr (positive y f))
  constructor
  · exact Nat.le_of_not_lt fun hi ↦ no ⟨_,_,_,load.1,test.1,yes,Or.inl hi⟩
  exact Nat.le_of_not_lt fun hi ↦ no ⟨_,_,_,load.1,test.1,yes,Or.inr hi⟩

noncomputable def below (m : Machine d k A V X) (s q : ℕ) (y : Bits d) :
    Finset (Row d k) := by
  classical
  exact univ.filter fun f ↦ ¬ Costs m s q y f

omit [Fintype A] [Fintype V] in
theorem below_iff (m : Machine d k A V X) (s q : ℕ) (y : Bits d) (f : Row d k) :
    f ∈ below m s q y ↔ ¬ Costs m s q y f := by
  classical
  simp [below]

theorem machine_fraction
    (big : scale (q+1) u w c ≤ B)
    (size : Fintype.card A * Fintype.card V ≤ 2 ^ w * rows B (q+1) ^ c)
    {m : Machine (B^4) (6*(q+1)+3) A V X}
    {goal : Test (B^4) (6*(q+1)+3)}
    (truth : ∀ y f b, goal y f b ↔ matchesAt y f b)
    (all : m.Executes (fun _ ↦ True) (fun _ ↦ True) goal) :
    (∑ y, (below m (B^4*u) q y).card)*B^6 < 2^(B^4)*(B^4)^(6*(q+1)+3) := by
  obtain ⟨t,rep⟩ := represented truth all
  exact rare big size t _ (fun y f member ↦ rep y f _ _ ((below_iff ..).mp member))

end BeeKEMVariants.Dynamic.Probe
