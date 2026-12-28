module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceReconcile
public import Proofs.BeeKEMVariants.D1.Tables.SpaceReceived
public import Proofs.BeeKEMVariants.D1.Tables.SpaceSecret
public import Proofs.BeeKEMVariants.D1.Tables.SpaceRead

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Wire

variable {Q M z n : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits}
    {W : Wire P} {A : Type}
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}
    {group : Word} {main aux : Meta.Tags M}
    {x : Fin M} {auth : Meta.Auth M} {us : List Word}

open Delivery

variable {f : Codec.Field k} {price : Fee M} {d : Delivery.Store M}
    {out : Delivery.Result M} {vs : List (Delivery.Frame M)} {i : ℕ}

variable (rpt : Report x f (bits z) auth price group
    (Meta.Produced tr W n k group main aux) d us vs out)

def records (le : n ≤ Q) (k : ℕ) (x : Fin M) (out : Delivery.Result M)
    (vs : List (Delivery.Frame M)) :=
  2 + coreAt tr le k x + Archives.account out.state vs + fragments tr n (extraAt tr n x vs)

def bitTotal (W : Wire P) (k : Code Word) (weight : (P z).SK → ℕ)
    (n window : ℕ) (x : Fin M) (out : Delivery.Result M) (vs : List (Delivery.Frame M)) :=
  Archives.rawBits out.state vs +
    encoded tr n (extraAt tr n x vs) (k.along (W.pk z)) (D1Wire.words (bits z)) +
    (Archives.after vs).book.bits + secretBits tr weight n window x

def recordLimit (n k : ℕ) (x : Fin M) (out : Delivery.Result M)
    (vs : List (Delivery.Frame M)) :=
  let held := heldMain tr n x vs
  2 + need tr n k x + 6*(Archives.occupied out.state vs).card +
    5*Archives.linkRows out.state vs + parentsCount tr n held +
    2*(alive tr n held).card + Archives.explicitRows out.state vs

include rpt in
theorem ledger (le : n ≤ Q) (honest : tr.lane = Recover.lane S z X)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (window : ℕ) (weight : (P z).SK → ℕ) :
    let held := heldMain tr n x vs
    let d := parentsCount tr n held
    let u := (alive tr n held).card
    let metadata := Delivery.weightBits x (Archives.retained vs)
    let data := materialBits d u k.width (bits z)
    let length := Delivery.lengthBits us
    Archives.Storage x k (bits z) us vs out.state ∧
    D1Access.Space (indexAt tr n window x) window (D1Ring.personal tr n x).card ∧
    (Archives.occupied out.state vs).card + (extraAt tr n x vs).card ≤ n ∧
    records tr le window x out vs ≤ recordLimit tr n window x out vs ∧
    bitTotal tr W k weight n window x out vs =
      Archives.contexts vs + metadata + data + (Archives.after vs).book.bits +
        secretBits tr weight n window x ∧
    bitTotal tr W k weight n window x out vs ≤
      Archives.contexts vs + 2*metadata + data +
        activeSlots tr n window x * largest tr weight ∧
    out.frames ≤ 65*length+1 ∧ out.keys ≤ 52*length := by
  intro held d u metadata data length
  obtain ⟨_,_,_,fits,_,balance,_,rows⟩ := reconcile tr rpt le honest raw ok
  have stored := Archives.storage rpt (Delivery.unique_produced tr)
  have cost := rpt.batch.cost
  have maxFrames := cost.frames
  have bound := input_lengths x vs
  rw [rpt.batch.canonical] at maxFrames bound
  have work := cost.keys
  have size : bitTotal tr W k weight n window x out vs =
      Archives.contexts vs + metadata + data + (Archives.after vs).book.bits +
        secretBits tr weight n window x := by
    rw [bitTotal,balance]
  refine ⟨stored,direct_index tr le window x,fits,?_,size,?_,?_,?_⟩
  · have core := direct_site tr le window x
    unfold records recordLimit
    dsimp only
    omega
  · have addr : (Archives.after vs).book.bits ≤ metadata := stored.keys
    have personal := secret_bits tr le weight window x
    rw [size]
    omega
  · unfold length
    omega
  · unfold length
    omega

end BeeKEMVariants.Dynamic.Space

end
