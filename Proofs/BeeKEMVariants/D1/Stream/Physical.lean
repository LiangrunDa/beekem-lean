module

public import Proofs.BeeKEMVariants.D1.Stream.Station
public import Proofs.BeeKEMVariants.D1.Wire.Engine
public import Proofs.BeeKEMVariants.D1.Index.DeliveryCostStream

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open D1Wire D1Wire.Meta ScalarTransfer.KeyLaw UniformEntry
open Cslib Turing.MultiTapeTM

variable (p : Inputs S W m t r) (x : Fin M) (c : Client M (P z).PK (P z).SK (Bits (bits z)) A)
    (d : Client M Word Word Word A) (k : ℕ)
    (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool)
    (X : Embedding.Draws S z (Q*(M+1))) (I : Addr Q M → Bits (bits z))

structure Physical (cap : ℕ) : Prop extends Account p x c d k w clock u X I (padded id cap) where
  localViews : LocalRun p x c k X I (padded id cap)
  send : D1Wire.Engine.Complete p x c d k w clock u X I (Codec.paddedField cap)
  receive : Delivery.Accounting.Prefixes p x c d k w clock u X I (padded id cap)
    (Codec.paddedField cap)

theorem physical {cap : ℕ}
    (valid : ∀ v : Seed S z, (W.pk z (generate S z v).1).length ≤ cap)
    (sim : Simulates S W z c d) (wit : Witness p x c d k w clock u X I) :
    Physical p x c d k w clock u X I cap := by
  let key := padded id cap
  have pos : 0 < key.width + bits z := by change 0 < cap+1+bits z;omega
  have bill := account (key:=key) p x c d k w clock u X I rfl valid wit sim
  exact ⟨bill,assemble_station p x c k X I rfl valid,
    Engine.complete (Codec.paddedField cap) wit sim valid pos,
    Delivery.Accounting.account bill sim rfl valid pos (Codec.paddedField cap)⟩

end BeeKEMVariants.Dynamic.Stream
end
