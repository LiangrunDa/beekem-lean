module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseSlots

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ}

variable {α β : Type} {xs : Patch α β} {w : Version Q M} {u : Run} {multi : Prop}

structure Charge (xs : Patch α β) (w : Version Q M) (v : ℕ) (multi : Prop) (u : Run) :
    Prop where
  exactCount : Exact u v w.n
  leaf : v ∈ leaves w.n
  reads : xs.length = w.dirty.card + 2
  writes : stores M xs = w.dirty.card + 1
  path : u.blocks = 8+6*Nat.log 2 v
  first : u.first M xs = 11+6*Nat.log 2 v+2*w.dirty.card
  sequential : ¬multi →
    u.first M xs ≤ 11+8*Nat.clog 2 w.n ∧ u.first M xs ≤ 13+8*Nat.log 2 v
  fork : multi → u.first M xs = 11+6*Nat.log 2 v+2*(w.n-1)

theorem Charge.hot (ok : Charge xs w v multi u) (single : ¬multi)
    {prior : D1Reset.Header Q M} {a : Variants.C1.Event (Fin M)} {id : Fin Q} {c : Change}
    (updated : D1Path.nextSize prior.size c = w.n)
    (edit : (Address.advance id a x prior c).steps ≤ 5+4*Nat.clog 2 (prior.size+1)) :
    (Address.advance id a x prior c).steps + u.first M xs + 1 ≤ 27+12*Nat.log 2 v := by
  have small := (ok.sequential single).2
  have width : prior.size ≤ w.n+1 := by
    rw [← updated]
    cases c <;> simp only [D1Path.nextSize] <;> omega
  have lo := (leaf_iff.mp ok.leaf).1
  have upper : Nat.clog 2 (prior.size+1) ≤ Nat.log 2 v+2 := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_succ]
    have lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) v
    omega
  omega

theorem Charge.rebuild (ok : Charge xs w v multi u) (fork : multi) {steps : ℕ}
    (time : steps ≤ 2+12*w.n) :
    steps + u.first M xs + 1 ≤ 14+6*Nat.log 2 v+14*w.n := by
  rw [ok.fork fork]
  omega

noncomputable section
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {cache : Cache Q M (P z).PK (Bits (bits z))}
  {wallet : ℕ → Option Word}

variable {p tr} {mem : i ∈ (tr.base n).state.hist.seen}

theorem Ready.charge (ok : Ready p tr cache n i mem x j b q v)
    (opened : Exact u v ((tr.base n).book i).n) :
    Charge (Recover.messages tr n i) ((tr.base n).book i) v
      (D1Wire.forked tr q ((tr.base n).state.hist.event i)) u := by
  obtain ⟨cost,first,one,fork⟩ := ok.budget opened
  exact ⟨opened,ok.located.leaf,ok.registered.examined,ok.registered.written,
    cost,first,one,fork⟩

end
end BeeKEMVariants.Dynamic.D1Traverse
