module

public import Proofs.BeeKEMVariants.D1.Stream.Online

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open D1Wire.Entropy

variable {d : Client M Word Word Word A}
    {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
    (p : Inputs S W m t r) (sim : Simulates S W z c d) (x : Fin M) (k : ℕ)
    (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool)

def sampled (d : Client M Word Word Word A) (x : Fin M) (k : ℕ) (w : ℕ → Bool)
    (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool) :=
  online d k w clock p.program z x (S.pairs z).length u

def Compatible (d : Client M Word Word Word A) (x : Fin M) (k : ℕ) (w : ℕ → Bool)
    (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool)
    (Y : Fin Q → Block M (S.pairs z).length (bits z)) (i : ℕ) :=
  ∀ j : Fin Q, j.val < i →
    let y := sampled p d x k w clock u j.val
    supply (b := bits z) d p.program z (S.pairs z).length y (u j) = post d p.program z y (Y j)

theorem align {i : ℕ} {Y : Fin Q → Block M (S.pairs z).length (bits z)}
    (ok : Compatible p d x k w clock u Y i) (j : ℕ) (le : j ≤ i) (cap : j ≤ Q) :
    sampled p d x k w clock u j = feed d x k w clock p.program z Y j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let q : Fin Q := ⟨j,cap⟩
    have eq := ih (Nat.le_of_succ_le le) (Nat.le_of_succ_le cap)
    unfold sampled online at eq ⊢
    unfold feed at eq ⊢
    rw [Sampling.next _ _ _ q,Sampling.next _ _ _ q,← eq,sparseStep,one]
    exact congrArg (advance d k w clock q _) (ok q le)

include sim in
theorem complete (i : ℕ) (le : i ≤ Q) :
    ∃ Y, Compatible p d x k w clock u Y i := by
  induction i with
  | zero => exact ⟨default,fun j h ↦ (Nat.not_lt_zero j.val h).elim⟩
  | succ i ih =>
    let q : Fin Q := ⟨i,le⟩
    obtain ⟨Y,ok⟩ := ih (Nat.le_of_succ_le le)
    have valid : Shaped d (sampled p d x k w clock u i) := by
      rw [align p x k w clock u ok i le_rfl (Nat.le_of_succ_le le)]
      exact shaped p sim x k w clock q Y
    obtain ⟨v,eq⟩ := extend d p.program z _ valid (u q) (S.pairs z).length (Y q)
    refine ⟨Function.update Y q v,?_⟩
    intro j lt
    by_cases e : j = q
    · subst j
      dsimp only
      rw [Function.update_self]
      exact eq
    · dsimp only
      rw [Function.update_of_ne e]
      exact ok j ((Nat.lt_succ_iff.mp lt).lt_of_ne (fun h ↦ e (Fin.ext h)))

end BeeKEMVariants.Dynamic.Stream
end
