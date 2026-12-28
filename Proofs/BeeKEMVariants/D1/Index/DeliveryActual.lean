module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryWords

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Wire

variable {Q M z n : ℕ} {q j : Fin Q} {a c : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}
    {group : Word} {main aux : Meta.Tags M} {v w : Meta.Frame (Fin M)}
variable {x y : Fin M} {auth : Meta.Auth M} {fee : Fee M} {i : ℕ} {rs : List Head.Link}
    {f : Codec.Field k} {s : IndexState M} {d : Store M} {us : List Word}
    {vs ws : List (Frame M)} {out : Result M}

theorem unique_produced : Unique (Meta.Produced tr W n k group main aux) :=
  fun _ _ a c same ↦ frame_unique tr a c same

theorem prices (f : Codec.Field k) (p : Frontier.Inputs S W m t r)
    (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (pos : 0 < k.width + bits z) (x : Fin M) :
    Priced (Meta.Produced tr W n k group main aux) x f (bits z) := by
  intro v made
  exact Codec.produced_service f p tr ordinary honest raw ok pos x made

theorem accepted_main (p : Frontier.Inputs S W m t r)
    (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (pub : tr.Posted q a)
    (check : auth a.author (Meta.signed x (Meta.message tr W q a k group (Meta.tagAt tr main q a)))
      (Meta.tagAt tr main q a) = true) :
    Meta.accept x auth group (Meta.submit p tr X q a k group (Meta.tagAt tr main q a)).value =
      some (Meta.message tr W q a k group (Meta.tagAt tr main q a)) := by
  let tag := Meta.tagAt tr main q a
  let frame := Meta.message tr W q a k group tag
  have owner : frame.info.header.name.1 = a.author := congrArg Prod.fst (Meta.author_count tr pub)
  rw [Meta.accept_iff,Meta.submit_eq p tr ordinary honest pub]
  refine ⟨⟨⟨Meta.message_fits tr honest pub ok _ _,(Meta.anchor_irrelevant ..).1⟩,?_⟩,rfl⟩
  change auth frame.info.header.name.1 (Meta.signed x frame) tag = true
  rw [owner]
  exact check

theorem actual_main (p : Frontier.Inputs S W m t r)
    (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (pub : tr.Posted q a) (before : q.val < n)
    (check : auth a.author (Meta.signed x (Meta.message tr W q a k group (Meta.tagAt tr main q a)))
      (Meta.tagAt tr main q a) = true) :
    Authenticated (Meta.Produced tr W n k group main aux) x auth group
      (Meta.submit p tr X q a k group (Meta.tagAt tr main q a)).value :=
  ⟨_,.inl ⟨q,before,a,pub,rfl⟩,accepted_main tr p ordinary honest ok pub check⟩

theorem actual_note (got : (tr.idx q).plan (tr.cmd q) = .receive y i)
    (add : (Meta.afterStation tr q y).files =
      Meta.issued tr q y rs :: (Meta.station tr q y).files) (before : q.val < n)
    (check : auth y (Meta.signed x
      (Meta.letter (tr.idx q).state group aux (Meta.issued tr q y rs)))
      (aux y (Meta.station tr q y).files.length) = true) :
    Authenticated (Meta.Produced tr W n k group main aux) x auth group
      (Meta.encode tr.anchor (Meta.letter (tr.idx q).state group aux (Meta.issued tr q y rs))) := by
  refine ⟨_,.inr ⟨q,before,y,i,rs,got,add,rfl⟩,(Meta.accept_iff ..).mpr ?_⟩
  exact ⟨⟨⟨rfl,(Meta.anchor_irrelevant ..).1⟩,check⟩,rfl⟩

theorem read_main (p : Frontier.Inputs S W m t r)
    (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = Recover.lane S z X)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (pub : tr.Posted q a)
    (summary : Batch x f (bits z) auth fee group (Meta.Produced tr W n k group main aux)
      vs s d us ws out)
    (arrived : (Meta.submit p tr X q a k group (Meta.tagAt tr main q a)).value ∈ us)
    (check : auth a.author (Meta.signed x (Meta.message tr W q a k group (Meta.tagAt tr main q a)))
      (Meta.tagAt tr main q a) = true) :
    let tag := Meta.tagAt tr main q a
    let base := Meta.message tr W q a k group tag
    ∃ h recd, Located x k (bits z) (vs ++ ws) (extend s ws) out.state base h recd ∧
      out.state.openAt h = some ⟨base,(transmit p tr X q a).value,
        (Meta.submit p tr X q a k group tag).value⟩ := by
  obtain ⟨h,recd,loc,hit⟩ := summary.received arrived
    (accepted_main tr p ordinary honest ok pub check)
  rw [Codec.keys_submit p tr ordinary honest pub raw ok] at hit
  exact ⟨h,recd,loc,hit⟩

theorem read_note {l : Ledger.State (Fin M)} {note : Head.Note (Fin M) Unit} (anchor : Fin M)
    (summary : Batch x f (bits z) auth fee group (Meta.Produced tr W n k group main aux)
      vs s d us ws out)
    (arrived : Meta.encode anchor (Meta.letter l group aux note) ∈ us)
    (check : auth note.signer (Meta.signed x (Meta.letter l group aux note))
      (aux note.signer note.seq) = true) :
    let base := Meta.letter l group aux note
    ∃ h recd, Located x k (bits z) (vs ++ ws) (extend s ws) out.state base h recd ∧
      out.state.openAt h = some ⟨base,[],Meta.encode anchor base⟩ := by
  have hit : Meta.accept x auth group (Meta.encode anchor (Meta.letter l group aux note)) =
      some (Meta.letter l group aux note) :=
    (Meta.accept_iff ..).mpr ⟨⟨⟨rfl,(Meta.anchor_irrelevant ..).1⟩,check⟩,rfl⟩
  exact summary.received arrived hit

end BeeKEMVariants.Dynamic.Delivery
