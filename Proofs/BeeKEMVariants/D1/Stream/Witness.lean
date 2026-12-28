module

public import Proofs.BeeKEMVariants.D1.Stream.Execution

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

structure Witness (p : Inputs S W m t r) (x : Fin M)
    (c : Client M (P z).PK (P z).SK (Bits (bits z)) A) (d : Client M Word Word Word A)
    (k : ℕ) (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool)
    (X : Embedding.Draws S z (Q*(M+1))) (I : Addr Q M → Bits (bits z)) : Prop where
  realization : Play.Realizes p z x c X k w clock
    (result d (sampled p d x k w clock u Q)) I
  output : (Play.external p z x X).run (Play.player c Q) k w clock =
    result d (sampled p d x k w clock u Q)
  prefixes : ∀ j ≤ Q, Accurate S W (Play.actual z x c X k (Play.threshold Q M false) I) j
    (sampled p d x k w clock u j)
  posts : ∀ q : Fin Q,
    let y := sampled p d x k w clock u q.val
    supply (b := bits z) d p.program z (S.pairs z).length y (u q) =
      material S W (Play.actual z x c X k (Play.threshold Q M false) I) q

include sim in
theorem witness : ∃ X I, Witness p x c d k w clock u X I := by
  obtain ⟨Y,good⟩ := complete p sim x k w clock u Q le_rfl
  obtain ⟨X,rfl⟩ := (blocks S z Q M).surjective Y
  obtain ⟨I,valid⟩ := Play.realizes p z x c X k w clock
  have eq := align p x k w clock u good
  have out := output p sim x k w clock X
  rw [← eq Q le_rfl le_rfl] at out
  have prefixes : ∀ j ≤ Q, Accurate S W (Play.actual z x c X k (Play.threshold Q M false) I) j
      (sampled p d x k w clock u j) := by
    intro j le
    rw [eq j le le]
    exact run_ok p sim valid.clocked j le
  refine ⟨X,I,?_,out,prefixes,?_⟩
  · rw [← out]
    exact valid
  · intro q
    exact (good q q.isLt).trans ((prefixes q.val q.isLt.le).post_eq sim p
      (X := X) rfl rfl)

theorem machine (a : Machine.Program) (l : ℕ) (tape : Word) (x : Fin (l+1)) :
    ∃ X I, Witness p x (D1Port.client S W a z l tape) (program a z l tape) k w clock u X I :=
  witness p (simulates S W z a l tape) x k w clock u

end BeeKEMVariants.Dynamic.Stream
end
