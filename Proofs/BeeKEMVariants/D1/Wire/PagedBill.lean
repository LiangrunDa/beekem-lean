module

public import Proofs.BeeKEMVariants.D1.Wire.PagedDecode

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

namespace TraceGate
open ScalarTransfer.KeyLaw UniformEntry Birth Head
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z i : ℕ} {q b : Fin Q} {a u : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    {key : Code Word} {is : List ℕ} {vs : List (Gate.File M)}
    {X : Embedding.Draws S z (Q*(M+1))}
    {tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A}

theorem ready_msg (f : Codec.Field key) (p : Frontier.Inputs S W m t r)
    (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted b u)
    (raw : key.raw = id) (ok : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1))
    (pos : 0 < key.width + bits z) (group auth : Word) (x : Fin M) :
    let v := Meta.message tr W b u key group auth
    let ps := represent (W.pk z) List.ofFn (tr.patch b)
    Codec.Service f (bits z) v ps (Meta.encode x v) (8000*(Meta.encode x v).length) ∧
      ps.length+1 ≤ (Meta.encode x v).length := by
  have good := Codec.submit_linear f p tr ordinary honest pub raw ok pos group auth
  have len := Codec.count_le_data p tr ordinary honest pub ok pos group auth
  dsimp only at good
  rw [transmit_eq p tr ordinary honest pub, Meta.submit_eq p tr ordinary honest pub,
    (Meta.anchor_irrelevant tr.anchor x _).1] at good
  rw [transmit_eq p tr ordinary honest pub] at len
  refine ⟨good,?_⟩
  rw [Meta.length_exact,Meta.contextBits,Meta.width]
  omega

theorem Received.bills (got : Received tr W q a key vs is)
    (f : Codec.Field key) (p : Frontier.Inputs S W m t r)
    (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = Recover.lane S z X)
    (raw : key.raw = id) (ok : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1))
    (pos : 0 < key.width + bits z) (x : Fin M) :
    Gate.Prepared x f (bits z) vs ∧ Gate.Fits x vs := by
  induction got with
  | nil => exact ⟨by intro _ h; contradiction,by intro _ h; contradiction⟩
  | msg _ pub _ _ group auth _ ih =>
    obtain ⟨good,price⟩ := ready_msg f p ordinary honest pub raw ok pos group auth x
    constructor
    · intro v mem
      rcases List.mem_cons.mp mem with rfl|rest
      · exact good
      exact ih.1 v rest
    intro v mem
    rcases List.mem_cons.mp mem with rfl|rest
    · exact price
    exact ih.2 v rest
  | note st doc group auth _ ih =>
    constructor
    · intro v mem
      rcases List.mem_cons.mp mem with rfl|rest
      · exact Codec.attachment f (bits z) x st doc group auth
      exact ih.1 v rest
    intro v mem
    rcases List.mem_cons.mp mem with rfl|rest
    · simp only [List.length_nil,Meta.length_exact,Meta.contextBits,Meta.width]
      omega
    exact ih.2 v rest

end TraceGate

end BeeKEMVariants.Dynamic.D1Wire.Paged
