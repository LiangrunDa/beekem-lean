module

public import Proofs.BeeKEMVariants.D1.Stream.Rates
public import Proofs.BeeKEMVariants.D1.Wire.Paged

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

variable (p : Inputs S W m t r) (d : Client M Word Word Word A) (x : Fin M)
    (k : ℕ) (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (X : Embedding.Draws S z (Q*(M+1)))
    {key : Code Word} (f : Codec.Field key)
    (group : Word) (tags aux : Tags M) (posted : Fin Q → Word)

structure Report : Prop extends Handling p d x k w clock u tr X f group tags aux posted where
  tariff : ∀ q a, tr.Posted q a →
    let sent := tagAt tr tags q a
    (∃ is : List ℕ, is.toFinset = Engine.inbox tr q a ∧
      ∃ v, Started p d x k w clock u tr X q a f group tags posted is v ∧
        Rates tr q a key group sent (S.pairs z).length
          (ready M (old (sampled p d x k w clock u q.val).pub a.author) is).val v) ∧
    (∀ mem v, Outgoing tr q a key group sent (S.pairs z).length mem v →
      Rates tr q a key group sent (S.pairs z).length mem v)

variable {p d x k w clock u tr X f group tags aux posted}

theorem Handling.report (h : Handling p d x k w clock u tr X f group tags aux posted) :
    Report p d x k w clock u tr X f group tags aux posted := by
  refine ⟨h,?_⟩
  intro q a pub
  obtain ⟨is,covers,v,run⟩ := h.cold q a pub
  have billed := run.2.2.2.2.2.1
  exact ⟨⟨is,covers,v,run,billed.rates pub⟩,fun _ _ out ↦ out.rates pub⟩
end Charge

end BeeKEMVariants.Dynamic.Stream
end
