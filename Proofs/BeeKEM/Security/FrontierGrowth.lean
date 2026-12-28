module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSmallBounds
public import Proofs.BeeKEM.Security.FrontierTargets

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.FrontierBound

open ByRequest.Static Levels.Online

variable {m q : Nat → Nat} {J : Shape.Curve m q}

theorem growth (pq : PolyBound q) (high : Shape.High J) :
    ∃ R : Nat → Nat, Growing R ∧ ∃ N, ∀ ⦃z k⦄, N ≤ z → 3 ≤ R z ∧
      ∀ ⦃i : Slot (q z)⦄ ⦃t : Transcript (User (m z))⦄, Shape.witness J z k i t →
        (q z + 1)^(R z) < Cuts.price (Varying.positive q z) k i t := by
  choose start late using fun n ↦ Small.eventual high (poly pq n)
  let R := fun z ↦ Nat.findGreatest (fun n ↦ start n ≤ z) z
  have mono : Monotone R := fun _ _ le ↦ Nat.findGreatest_mono (fun _ ok ↦ ok.trans le) le
  have rise (n : Nat) : ∃ l, ∀ z ≥ l, n ≤ R z := by
    refine ⟨max n (start n),fun z hz ↦ ?_⟩
    exact Nat.le_findGreatest (max_le_iff.mp hz).1 (max_le_iff.mp hz).2
  refine ⟨R,⟨mono,fun z ↦ Nat.findGreatest_le z,rise⟩,max 3 (start 3),?_⟩
  intro z k hz
  obtain ⟨le,ready⟩ := max_le_iff.mp hz
  have now : start (R z) ≤ z :=
    Nat.findGreatest_spec (P := fun n ↦ start n ≤ z) le ready
  exact ⟨Nat.le_findGreatest le ready,fun _ _ yes ↦ late (R z) now yes⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.FrontierBound
