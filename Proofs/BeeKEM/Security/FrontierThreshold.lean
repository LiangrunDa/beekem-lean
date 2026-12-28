module

public import Proofs.BeeKEM.Security.FrontierGrowth
public import Proofs.BeeKEM.Security.FrontierFib
public import Proofs.BeeKEM.Security.FrontierSilent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.FrontierBound

open ByRequest.Static Levels.Online Frontier Accounting
open Transfer.Output (Sub never)

variable {m q : Nat → Nat} {J : Shape.Curve m q}

def conflict (m q : Nat → Nat) : Many.Test m q := fun z k i t ↦
  CountTests.denied m q z k i t ∧ (TracePlan.Unseen i t ∨
    9 ≤ q z ∧ Frontier.extra 3 i t ∧ timing k i t)

theorem conflict_sub : Sub (CountTests.denied m q) (conflict m q) := by
  refine ⟨0,?_⟩
  intro z k _ pos _ i t run hit denied
  refine ⟨denied,or_iff_not_imp_left.mpr fun clear ↦ ?_⟩
  have bad := denied_nine (d := 3) run hit pos denied.2 clear
  exact ⟨bad.1,bad.2.1,timing_of_denied run hit pos denied.2 clear⟩

def steep (J : Shape.Curve m q) (R : Nat → Nat) : Many.Test m q := fun z k i t ↦
  let p := Varying.positive q z
  Small.wide J z k i t ∧ 3 ≤ R z ∧ Frontier.extra (R z) i t ∧
    (q z + 1)^(R z) < Cuts.price p k i t ∧
    Cuts.price p k i t ≤ Nat.fib (q z + (emptyReads t).card) ∧
    R z < Cuts.edits p k i t ∧ R z < localBound k i t ∧
    R z + 2 ≤ t.log.countP readOnly ∧
    R z < (Frontier.audience t ∪ emptyReads t).card + 1 + t.log.countP delivery ∧
    3 * R z + 4 ≤ q z + (emptyReads t).card

theorem steep_sub (pq : PolyBound q) (high : Shape.High J) :
    ∃ R : Nat → Nat, Growing R ∧ Sub (Shape.witness J) (steep J R) := by
  obtain ⟨R,grow,N,late⟩ := growth pq high
  obtain ⟨M,wider⟩ := Small.widen pq high
  refine ⟨R,grow,max N M,?_⟩
  intro z k ge pos cap i t run hit yes
  obtain ⟨geN,geM⟩ := max_le_iff.mp ge
  obtain ⟨d₀,cost⟩ := late (k := k) geN
  have big := cost yes
  have full := yes.2.1
  have huge : R z < Cuts.edits (Varying.positive q z) k i t :=
    lt_of_not_ge fun low ↦ big.not_ge ((Cuts.edits_bound run hit full).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) low))
  refine ⟨wider geM pos cap run hit yes,d₀,expensive run hit d₀ full big,big,
    fib_all run hit full,huge,huge.trans_le (edits_local run hit),
    (Nat.succ_le_succ huge).trans (edits_read run hit),
    huge.trans_le (edits_traffic run hit.2.2),?_⟩
  have size := joint run hit full
  unfold Cuts.edits at huge
  unfold Cuts.total Cuts.edits at size
  omega

theorem steep_visible {R : Nat → Nat} {z k : Nat} {i : Slot (q z)}
    {t : Transcript (User (m z))} (yes : steep J R z k i t) (vis : TracePlan.Visible t) :
    3 * R z + 4 ≤ q z ∧ R z ≤ 2 * t.log.countP delivery ∧
      (q z + 1)^(R z) < Nat.fib (q z) := by
  obtain ⟨_,_,_,big,small,_,_,_,traffic,div⟩ := yes
  rw [no_empty vis,Finset.card_empty,add_zero] at small div
  rw [no_empty vis,Finset.union_empty] at traffic
  have count := count_audience t
  exact ⟨div,by omega,big.trans_le small⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.FrontierBound
