module

public import Proofs.BeeKEMVariants.D1.Protocol.HotWireMerge

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.HotWire

open BeeKEMVariants Security Head.LocalName
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M z : ℕ} {q b : Fin Q} {a x : Fin M} {e : Event (Fin M)} {i n : ℕ}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}

def Frames (W : Wire P) (n : ℕ) (k : Code Word) (group : Word) (main aux : Meta.Tags M)
    (xs : List (Meta.Item M)) : Prop :=
  ∃ vs : List (Meta.Frame (Fin M)),
    vs.map Meta.cachePacket = xs ∧
    (∀ v ∈ vs, Meta.Produced tr W n k group main aux v) ∧
    ∀ x (authentic : Meta.Auth M),
      (∀ v ∈ vs, authentic v.info.header.name.1 (Meta.signed x v) v.auth = true) →
      Meta.intake x authentic group (vs.map (Meta.encode x)) = some xs

theorem frames (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (bound : n ≤ Q) (group : Word) (main aux : Meta.Tags M)
    (xs : List (Meta.Item M)) (inside : ∀ v ∈ xs, Meta.pool tr n v) :
    Frames tr W n k group main aux xs := by
  obtain ⟨vs,proj,made⟩ := Meta.realize tr bound W k group main aux xs inside
  exact ⟨vs,proj,made,fun x authentic valid ↦
    (Meta.intake_encode x authentic group vs
      (fun v hv ↦ Meta.produced_fit tr honest ok (made v hv)) valid).trans
        (congrArg some proj)⟩

def letters (n : ℕ) (b : Fin Q) (e : Event (Fin M)) :=
  (notes tr n b e).map Packet.aux

theorem debt_frames (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (le : b.val ≤ n) (bound : n ≤ Q) (group : Word) (main aux : Meta.Tags M)
    (e : Event (Fin M)) :
    Frames tr W n k group main aux (letters tr n b e) := by
  apply frames tr honest ok bound
  intro v hv
  obtain ⟨h,old,rfl⟩ := List.mem_map.mp hv
  exact notes_in tr le bound e h old

structure Material (W : Wire P) (n : ℕ) (b : Fin Q) (e : Event (Fin M))
    (k : Code Word) (group : Word) (main aux : Meta.Tags M)
    (xs : List (Meta.Item M)) (db : Cache (Fin M)) : Prop where
  supply : Supply tr n b e xs db
  frames : Frames tr W n k group main aux xs
  archive : Frames tr W n k group main aux (letters tr n b e)
  correct : ∀ x, inspect (cells tr n b e x xs db) =
    some (D1Paid.checks (tr.base n).state x (tr.idx b).state.hist.rank)
  head : (refs tr b e).length ≤ Meta.beforeCount tr b e + 2 ∧
    (¬ forked tr b e → (refs tr b e).length ≤ 1)
  limit : ((refs tr b e).filterMap Sum.getRight?).length ≤ 1
  headReads : ∀ x, (cells tr n b e x xs db).length = (refs tr b e).length
  replay : ∀ x,
    let book := prepared tr n x xs
    book.values = settledBits (tr.base n).state x xs ∧ book.items = xs.length ∧
    book.pointers = pointers xs ∧
    book.marks = ((tr.base n).state.hist.dag.past (tr.idx b).state.hist.rank).card
  freshNames : ∀ x, (missing tr n b e x xs).length =
    (fresh tr n x (tr.idx b).state.hist.rank).card
  source : ∀ x, ∀ key ∈ missing tr n b e x xs,
    key ∈ visible (xs ++ [.real (Meta.causal tr b e)]) ∧
    ∃ c : Fin Q, c.val < n ∧ ∃ a, tr.Posted c a ∧ (Stamp.fields tr c a).name = key ∧
      (Stamp.fields tr c a).packet.event =
        (tr.base n).state.hist.event (D1Paid.resolve (tr.base n).state key)

theorem material (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (pub : tr.Posted b e) (prior : b.val < n) (bound : n ≤ Q) (group : Word)
    (main aux : Meta.Tags M) :
    ∃ xs db, Material tr W n b e k group main aux xs db := by
  obtain ⟨xs,db,h⟩ := supply tr pub prior bound
  exact ⟨xs,db,h,frames tr honest ok bound group main aux xs (Meta.in_pool tr h.path),
    debt_frames tr honest ok prior.le bound group main aux e,
    exact_flags tr pub prior bound h.path h.ready,
    bounds tr pub,one_aux tr _ _,fun x ↦ (visits tr pub n x xs db).1,
    preparation tr h,needed tr h,fun _ _ mem ↦ source_at tr pub prior bound h mem⟩

end Proofs.BeeKEM.Variants.C1.HotWire
