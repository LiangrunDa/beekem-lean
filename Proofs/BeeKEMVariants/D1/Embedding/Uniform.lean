module

public import Proofs.BeeKEMVariants.D1.Embedding.Finite
public import Proofs.BeeKEMVariants.D1.Machine.Uniform
public import Proofs.BeeKEMVariants.D1.Machine.Index

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Embedding
open Finset Replay Controller Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret Oracle.OneKey.Meter ScalarTransfer UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators

open UniformChoice Vault D1Bounds
open scoped ENNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {Ω A : ℕ → Type} [∀ z, Fintype (Ω z)]
    (S : Setup P bits) (wire : PPT.Wire P)
    (D : ∀ z, ℕ → Ω z → Actor (B q m z) (P z).PK (P z).SK (Bits (bits z)) (A z))
    (addr : ∀ z, Fin (Q q z) ↪ Fin (B q m z))

def Implements (d : ℕ) (C : Code) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ K q z → ∀ (j : Fin (Q q z)) (s : Bool)
    (a : Address (B q m z) (R q m 0 d z) (D1Index.depth m z))
    (mode : Bool) (x y : Seed S z) (u : Bits (bits z)),
    let i := (D1Index.index j s a).val
    let v := entry S z mode x y u
    C.accept ((z,k),(i,i),true) (PPT.Wire.keyInput S wire PPT.Frontier.frame z v) =
      addressTest S z (D z k) (addr z) (R q m 0 d z) (M m z) j s a v

variable {S wire D addr}

theorem Implements.close {d z k : ℕ} {C : Code} {η : ℝ}
    (sim : Implements S wire D addr d C)
    (lo : 1 ≤ k) (hi : k ≤ K q z)
    (h : ∀ i e b, |diff S (D1Uniform.scores S wire
      (D1Index.size q m (R q m 0 d)) C) z k i e b| ≤ η) :
    Close S z (D z k) (addr z) (R q m 0 d z) (M m z) η := by
  intro j s a
  let i := D1Index.index j s a
  have hh := h i i true
  have eq (mode : Bool) :
      rate S z mode (D1Uniform.scores S wire (D1Index.size q m (R q m 0 d))
        C z k i i true) =
      rate S z mode (addressTest S z (D z k) (addr z) (R q m 0 d z) (M m z) j s a) := by
    unfold rate
    refine expect_congr rfl fun x _ ↦ expect_congr rfl fun y _ ↦ expect_congr rfl fun u _ ↦ ?_
    exact sim z k lo hi j s a mode x y u
  unfold UniformChoice.diff at hh
  rw [eq true,eq false] at hh
  exact hh

section

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem uniform_bound
    (p : PPT.Frontier.Inputs S wire m q r) (secure : PPT.Frontier.HKR S wire)
    (clip : ∀ z k, 1 ≤ k → delta S z (D z k) = delta S z (D z (min k (K q z))))
    (elig : ∀ z k, 1 ≤ k → k ≤ K q z → Eligible S z (D z k) (addr z))
    (checks : ∀ z k, 1 ≤ k → k ≤ K q z → Checks S z (D z k) (addr z) (M m z))
    (build : ∀ d, ∃ C : Code, Implements S wire D addr d C) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |delta S z (D z k)|) := by
  apply D1Uniform.conclude_hkr (Δ := fun z k ↦ delta S z (D z k)) p secure 0 clip
  intro d
  obtain ⟨C,sim⟩ := build d
  have hR := R_time p.size.queries p.size.members 0 d
  let N := D1Index.size q m (R q m 0 d)
  refine ⟨N,N,C,D1Index.size_time p.size.queries p.size.members hR,
    D1Index.size_poly p.size.queries p.size.members hR,?_⟩
  intro z k lo hi η _ h
  have step := finite_bound S z (D z k) (addr z) (R q m 0 d z) (M m z)
    (Nat.succ_pos _) (elig z k lo hi) (checks z k lo hi) (sim.close lo hi h)
  show |delta S z (D z k)| ≤ retryError q m 0 d z + (N z : ℝ) * η
  have he : Replay.tasks (Nat.clog 2 (M m z)+1) = D1Bounds.tasks m 0 z := by
    rw [Replay.tasks_eq, D1Bounds.tasks, Nat.add_zero, D1Bounds.H, Nat.add_comm 1]
    rfl
  rw [he] at step
  unfold N
  rw [D1Index.size_eq]
  exact step

end

end BeeKEMVariants.Dynamic.Embedding
end
