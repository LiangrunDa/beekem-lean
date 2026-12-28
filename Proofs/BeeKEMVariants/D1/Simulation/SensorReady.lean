module

public import Proofs.BeeKEMVariants.D1.Simulation.Sensor
public import Proofs.BeeKEMVariants.D1.Simulation.Endpoint

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Sensor

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret Oracle.OneKey.Meter ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller

open Fields (readBit readBit_ofFn bitTab bitTab_value allBelow allBelow_iff)

open D1Bounds

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {State : ℕ → Type} {R : Reader}
    {D : ∀ z, ℕ → Word → Vault.Actor (B q m z) (P z).PK (P z).SK (Bits (bits z)) (State z)}
    {addr : ∀ z, Fin (Q q z) ↪ Fin (B q m z)}

def Reader.Scans (R : Reader) (S : Setup P bits) (W : Wire P) {m q : ℕ → ℕ}
    (r : ℕ → ℕ) {State : ℕ → Type}
    (D : ∀ z, ℕ → Word → Vault.Actor (B q m z) (P z).PK (P z).SK (Bits (bits z)) (State z))
    (addr : ∀ z, Fin (Q q z) ↪ Fin (B q m z)) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ K q z → ∀ (j : Fin (Q q z)) (s : Bool)
      (player ideals : Word), player.length = r z → ideals.length = B q m z * bits z →
    let actor := D z k player
    let words := fun i : Fin (B q m z) ↦ KeyLaw.readBits (bits z)
      (Product.part (bits z) i.val ideals)
    let h : Endpoint.Header := ((z,k),(j.val,s),player,ideals)
    (∀ d, R.collect (h,D1Exec.laneCode S W z d) =
      snapshot (primitive S z) d actor (offset (addr z j) s) words (addr z j)) ∧
    (∀ b : Fin (B q m z), R.session (h,b.val) = D1Exec.isSession (actor.role b))

theorem Reader.correct (proof : R.Scans S W r D addr) : Endpoint.Correct R.engine S W r D addr := by
  intro z k low high j s player ideals lp li
  obtain ⟨run,role⟩ := proof z k low high j s player ideals lp li
  exact R.exact run role

theorem Reader.correctAt (proof : R.Scans S W r D addr) (p : Inputs S W m q r) (d : ℕ) :
    Concrete.CorrectAt S W D addr r d (Endpoint.machine p R.engine) :=
  (Reader.correct proof).correctAt p d

end BeeKEMVariants.Dynamic.Embedding.Sensor
