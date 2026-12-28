module

public import Proofs.BeeKEMVariants.D1.Wire.WireHeadOrigin

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}

theorem anchor_irrelevant (x y : Fin M) (v : Frame (Fin M)) :
    encode x v = encode y v ∧ signed x v = signed y v := ⟨rfl,rfl⟩

theorem checked_same (x y : Fin M) (u : Word) (v : Frame (Fin M)) :
    checked x u = some v ↔ checked y u = some v := by
  rw [checked_iff,checked_iff,(anchor_irrelevant x y v).1]

abbrev Auth (M : ℕ) := Fin M → Word → Word → Bool

def accept (x : Fin M) (authentic : Auth M) (group u : Word) :=
  (verify x authentic u).filter fun v ↦ v.group == group

theorem accept_iff (x : Fin M) (authentic : Auth M) (group u : Word) (v : Frame (Fin M)) :
    accept x authentic group u = some v ↔
      ((v.fits ∧ encode x v = u) ∧
        authentic v.info.header.name.1 (signed x v) v.auth = true) ∧ v.group = group := by
  rw [accept,Option.filter_eq_some_iff,verify_iff,beq_iff_eq]

def unpack (x : Fin M) (authentic : Auth M) (group : Word) (k : Code Word) (b : ℕ) (u : Word) :
    Option (Record (Fin M) × Head.LocalName.Packet (Fin M) Unit × Patch Word Word) := do
  let v ← accept x authentic group u
  let ps := keyPackets k b v
  if ps.2 = [] then some (v.info,cachePacket v,ps.1) else none

theorem unpack_attach (x : Fin M) (authentic : Auth M) (group : Word) (k : Code Word)
    (b : ℕ) (s : Ledger.State (Fin M)) (p : Head.Note (Fin M) Unit) (auth : Word)
    (ok : authentic p.signer (signed x (attach s p group auth)) auth = true) :
    let v := attach s p group auth
    unpack x authentic group k b (encode x v) =
      some (v.info,.aux (Head.LocalName.note (Head.LocalName.address s) p),[]) := by
  have good : accept x authentic group (encode x (attach s p group auth)) =
      some (attach s p group auth) := (accept_iff ..).mpr ⟨⟨⟨rfl,rfl⟩,ok⟩,rfl⟩
  dsimp only [unpack]
  rw [good]
  rfl

variable (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}

theorem unpack_submit (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (group auth : Word) (x : Fin M) (authentic : Auth M)
    (valid : authentic a.author (signed x (message tr W q a k group auth)) auth = true) :
    unpack x authentic group k (bits z) (submit p tr X q a k group auth).value =
      some (info tr q a k,.real (causal tr q a),represent (W.pk z) List.ofFn (tr.patch q)) := by
  let v := message tr W q a k group auth
  have good : accept x authentic group (submit p tr X q a k group auth).value = some v := by
    have who : v.info.header.name.1 = a.author := congrArg Prod.fst (author_count tr pub)
    rw [accept_iff,who,(anchor_irrelevant x tr.anchor v).1]
    exact ⟨⟨⟨message_fits tr honest pub ok group auth,
      (submit_eq p tr ordinary honest pub k group auth).symm⟩,valid⟩,rfl⟩
  have got : keyPackets k (bits z) v = (represent (W.pk z) List.ofFn (tr.patch q),[]) :=
    packet_fields tr honest pub raw ok group auth
  simp only [unpack,good,Option.bind_eq_bind,Option.bind_some,got]
  rfl

end BeeKEMVariants.Dynamic.D1Wire.Meta
