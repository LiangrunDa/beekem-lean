module

public import Proofs.BeeKEMVariants.D1.Paths.AccessLocate

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

open D1Traverse
variable {Q M n j v k z : ℕ} {β : Type} {w : Wallet Q β}
  {C : Local} {encode : β → Word} {src : Source (Symbol Q M)} {cell : Entry Q M}

structure Billed (n : ℕ) (result : Option Run) (m : Meter) : Prop where
  output : m.out = result
  indices : m.indices ≤ 5
  limit : m.blocks ≤ 12 + 6*Nat.clog 2 n
  miss : result = none → m.shares = 0 ∧ m.blocks ≤ 8 + Nat.clog 2 n
  success : ∀ y, result = some y → m.blocks = namedCost y ∧ m.indices = 5 ∧
    m.shares = y.shares ∧ m.shares ≤ Nat.clog 2 n + 1

theorem skip_ok (n b : ℕ) (le : b ≤ 3) : Billed n none (.skip b) := by
  refine ⟨rfl,?_,?_,fun _ ↦ ⟨rfl,?_⟩,fun _ h ↦ by contradiction⟩ <;>
    dsimp only [Meter.indices,Meter.blocks] <;> omega

theorem opened_ok {y : Run} (ok : Exact y v n) : Billed n (some y) (.opened y 3) := by
  obtain ⟨_,bound⟩ := charged_bound ok
  refine ⟨rfl,le_rfl,?_,fun h ↦ by contradiction,?_⟩
  · rw [meter_success ok,namedCost]
    omega
  intro u hit
  cases hit
  refine ⟨meter_success ok,rfl,rfl,?_⟩
  change y.shares ≤ _
  exact ok.path.2.2.1.trans_le (Nat.succ_le_succ ok.depth)

theorem expired_ok (cost : (w.scan k j).2 ≤ 3) (depth : Nat.log 2 v ≤ Nat.clog 2 n) :
    Billed n none (.expired (Nat.log 2 v) (w.scan k j).2) := by
  refine ⟨rfl,?_,?_,fun _ ↦ ⟨rfl,?_⟩,fun _ h ↦ by contradiction⟩ <;>
    dsimp only [Meter.indices,Meter.blocks] <;> omega

end BeeKEMVariants.Dynamic.D1Access
