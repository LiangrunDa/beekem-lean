module

public import Proofs.BeeKEMVariants.D1.Wire.WireHeadCost

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}

def keyPackets (k : Code Word) (b : ℕ) (v : Frame (Fin M)) : Patch Word Word × Word :=
  match v.info.kind with
  | .inl _ => ([],v.data)
  | .inr d =>
    read k (fixed id b) M (dirtyFor d.leaves d.edit)
      (d.op.event v.info.header.name.1).row.isSome v.data

noncomputable section

variable (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}

def keySize (q : Fin Q) (a : Variants.C1.Event (Fin M)) (k : Code Word) :=
  payload k.width (bits z) (tr.frame q).dirty.card a.row.isSome

def info (q : Fin Q) (a : Variants.C1.Event (Fin M)) (k : Code Word) :=
  record tr q a (keySize tr q a k)

def message (W : Wire P) (q : Fin Q) (a : Variants.C1.Event (Fin M)) (k : Code Word)
    (group auth : Word) : Frame (Fin M) :=
  ⟨group,info tr q a k,write (k.along (W.pk z)) (words (bits z)) (tr.patch q),auth⟩

def submit (X : Embedding.Draws S z (Q*(M+1))) (q : Fin Q) (a : Variants.C1.Event (Fin M))
    (k : Code Word) (group auth : Word) : Work Word :=
  outgoing p tr X q a k (preamble tr.anchor group (info tr q a k) auth) auth

theorem submit_eq (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (k : Code Word) (group auth : Word) :
    (submit p tr X q a k group auth).value = encode tr.anchor (message tr W q a k group auth) :=
  outgoing_eq p tr ordinary honest pub _ _ _

theorem message_size (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1)) (group auth : Word) :
    (message tr W q a k group auth).data.length = keySize tr q a k := by
  have valid := valid_generated tr (k := k.along (W.pk z)) honest ok q
  rw [message,patch_eq tr pub]
  dsimp only
  rw [write_length valid,live_eq tr pub]
  rfl

theorem message_fits (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1)) (group auth : Word) :
    (message tr W q a k group auth).fits :=
  message_size tr honest pub ok group auth

theorem packet_fields (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (group auth : Word) :
    keyPackets k (bits z) (message tr W q a k group auth) =
      (represent (W.pk z) List.ofFn (tr.patch q),[]) := by
  let c := k.along (W.pk z)
  have valid := valid_generated tr (k := c) honest ok q
  have rep : c.raw = W.pk z := by
    funext y
    exact congrFun raw _
  change read k (fixed id (bits z)) M (dirtyFor (tr.frame q).n (actionData tr q a))
    ((operation (tr.idx q).state.hist a).event (causal tr q a).name.1).row.isSome
    (write c (words (bits z)) (tr.patch q)) = _
  rw [dirty_eq tr pub,author_count tr pub,operation_event,patch_eq tr pub,live_eq tr pub]
  rw [← read_along k (fixed id (bits z)) (W.pk z) (fun v : Bits (bits z) ↦ List.ofFn v)]
  have h := read_write valid M (tr.frame q).dirty a.row.isSome []
  rw [List.append_nil,rep] at h
  exact h

theorem parse_submit (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1)) (group auth rest : Word) :
    parse tr.anchor ((submit p tr X q a k group auth).value ++ rest) =
      (message tr W q a k group auth,rest) := by
  rw [submit_eq p tr ordinary honest pub]
  exact parse_encode _ _ (message_fits tr honest pub ok group auth) rest

theorem checked_submit (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1)) (group auth : Word) :
    checked tr.anchor (submit p tr X q a k group auth).value =
      some (message tr W q a k group auth) :=
  (checked_iff ..).mpr ⟨message_fits tr honest pub ok group auth,
    (submit_eq p tr ordinary honest pub k group auth).symm⟩

theorem verify_submit (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1)) (group auth : Word)
    (authentic : Fin M → Word → Word → Bool) :
    verify tr.anchor authentic (submit p tr X q a k group auth).value =
      some (message tr W q a k group auth) ↔
      authentic a.author (signed tr.anchor (message tr W q a k group auth)) auth = true := by
  have who : (message tr W q a k group auth).info.header.name.1 = a.author :=
    congrArg Prod.fst (author_count tr pub)
  rw [verify_iff,who,and_iff_right (And.intro (message_fits tr honest pub ok group auth)
    (submit_eq p tr ordinary honest pub k group auth).symm)]
  rfl

theorem length_submit (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1)) (group auth : Word) :
    (submit p tr X q a k group auth).value.length = contextBits group auth +
      metadataBits tr.anchor (info tr q a k) + keySize tr q a k := by
  rw [submit_eq p tr ordinary honest pub,length_exact,message_size tr honest pub ok]
  rfl

end
end BeeKEMVariants.Dynamic.D1Wire.Meta
