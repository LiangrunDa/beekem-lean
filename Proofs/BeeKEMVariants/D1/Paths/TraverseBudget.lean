module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseTrace

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ}

def Run.first {α β : Type} (u : Run) (M : ℕ) (xs : Patch α β) :=
  u.blocks + xs.length + stores M xs

theorem leaf_bound {n : ℕ} (hv : v ∈ leaves n) : Nat.clog 2 n ≤ Nat.log 2 v + 1 :=
  Nat.clog_le_of_le_pow ((leaf_iff.mp hv).1.trans
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) v).le)

noncomputable section
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {cache : Cache Q M (P z).PK (Bits (bits z))}
  {wallet : ℕ → Option Word}

variable {p tr} {mem : i ∈ (tr.base n).state.hist.seen} {u : Run}

theorem Ready.budget (ok : Ready p tr cache n i mem x j b q v)
    (opened : Exact u v ((tr.base n).book i).n) :
    let a := (tr.base n).state.hist.event i
    let w := (tr.base n).book i
    let d := Nat.log 2 v
    let time := u.first M (Recover.messages tr n i)
    u.blocks = 8+6*d ∧ time = 11+6*d+2*w.dirty.card ∧
    (¬ D1Wire.forked tr q a → time ≤ 11+8*Nat.clog 2 w.n ∧ time ≤ 13+8*d) ∧
    (D1Wire.forked tr q a → time = 11+6*d+2*(w.n-1)) := by
  dsimp only [Run.first]
  have byLeaf := leaf_bound ok.located.leaf
  have depth := opened.depth
  have exactCost := opened.counts.2.2.2.2.2.2.1
  rw [exactCost,ok.registered.examined,ok.registered.written]
  refine ⟨rfl,by omega,?_,?_⟩
  · intro hot
    have bound := ok.registered.ordinary hot
    omega
  intro fork
  rw [ok.registered.merged fork]
  omega

end
end BeeKEMVariants.Dynamic.D1Traverse
