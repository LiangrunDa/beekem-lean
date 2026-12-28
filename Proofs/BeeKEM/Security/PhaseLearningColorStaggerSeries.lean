module

public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerLaw
public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger

open Wide
open Cost (Tick)
open LocalCycles.Meter.Binary (succ poly_budget)
open LocalCycles.Meter

namespace Roster

variable {P : Nat → Suite} {n m r d p : Nat → Nat}

abbrev Initial (P : Nat → Suite) (m : Nat → Nat) := ∀ z, SelectSize (P z) (m z)
abbrev WithTags (P : Nat → Suite) (m q : Nat → Nat) :=
  ∀ z, (Wide.Slot (q z) → (P z).PK) → SelectSize (P z) (m z)

def direct (n r d : Nat → Nat) (choose : Initial P m) : Stagger.Raw P (succ n) (succ m) :=
  fun z ↦ (ballot (P z) (n z) (m z) (r z) (d z) (choose z)).dispatch

def branch (n r d : Nat → Nat) (choose : WithTags P m (Binary.budget m r d)) :
    Stagger.Flex P (succ n) (succ m) (Binary.budget m r d) :=
  fun z tag ↦ ⟨(ballot (P z) (n z) (m z) (r z) (d z) (choose z tag)).dispatch,4⟩

def total (n m r d p : Nat → Nat) := fun z ↦
  Ballot.price (m z+1) (n z) (Binary.budget m r d z+1) (fee (m z) (p z))

theorem total_poly (pn : PolyBound n) (pm : PolyBound m) (pr : PolyBound r)
    (pd : PolyBound d) (pp : PolyBound p) : PolyBound (total n m r d p) :=
  Ballot.price_poly (Binary.poly pm) pn (Binary.poly (poly_budget pm pr pd)) (fee_poly pm pp)

theorem direct_fits {choose : Initial P m} (cost : ∀ z keys, (choose z keys).steps ≤ p z) :
    RawFits (direct n r d choose) (Binary.budget m r d) (total n m r d p) :=
  fun z ↦ Ballot.bounded _ (fits _ (cost z))

theorem branch_fits {choose : WithTags P m (Binary.budget m r d)}
    (cost : ∀ z tag keys, (choose z tag keys).steps ≤ p z) :
    FlexFits (branch n r d choose) (total n m r d p) := by
  intro z tag
  refine ⟨?_,Ballot.bounded _ (fits _ (cost z tag))⟩
  simp only [branch,total,Ballot.price,fee]
  omega

end Roster

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger
