module

public import Proofs.BeeKEMVariants.D1.Stream.Scale

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

namespace Charge
open D1Wire D1Wire.Meta ScalarTransfer.KeyLaw UniformEntry
variable {α β γ : Type} {q : Fin Q} {a : Variants.C1.Event (Fin M)}

variable {d : Client M Word Word Word A}
    {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
    {p : Inputs S W m t r} {x : Fin M} {k : ℕ}
    {w : ℕ → Bool} {clock : Fin Q → Bits (bits z)} {u : Fin Q → ℕ → Bool}
    {X : Embedding.Draws S z (Q*(M+1))} {I : Addr Q M → Bits (bits z)}
    {tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A}
    {mem : Paged.PublicRAM} {is : List ℕ} {key : Code Word}
    {group auth : Word} {v : Paged.Result Q}
variable {seed : ℕ}

def Rates (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (q : Fin Q) (a : Variants.C1.Event (Fin M)) (key : Code Word)
    (group auth : Word) (seed : ℕ) (mem : Paged.PublicRAM) (v : Paged.Result Q) :=
  let N := (tr.frame q).n
  let I := PriceWidth.bound M (Q-1) key.width (bits z)
  let fit := Within v mem group auth seed (bits z) key.width I
  a.row.isSome → (¬forked tr q a → fit (Nat.clog 2 (N+2)+1)) ∧ fit (N+1)

theorem Outgoing.rates (ok : Outgoing tr q a key group auth seed mem v) (pub : tr.Posted q a) :
    Rates tr q a key group auth seed mem v := by
  intro live
  let N := (tr.frame q).n
  have widths := PriceWidth.posted tr pub key.width (bits z)
  obtain ⟨simple,any⟩ := ok.session live
  refine ⟨fun single ↦ ?_,?_⟩
  · apply scale _ _ _ _ (widths.session true) (simple single)
    · omega
    · exact (Nat.clog_mono_right 2 (Nat.le_add_right N 2)).trans (Nat.le_succ _)
    · exact Nat.le_succ _
    · omega
  · apply scale _ _ _ _ (widths.rebuild true) any
    · omega
    · omega
    · exact PriceWidth.height_le (N+1)
    · omega
end Charge

end BeeKEMVariants.Dynamic.Stream
end
