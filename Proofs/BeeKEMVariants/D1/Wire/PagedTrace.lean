module

public import Proofs.BeeKEMVariants.D1.Wire.PagedFlow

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

def label (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (q : Fin Q) (j : ℕ) := LocalName.address (tr.idx q).state j

theorem unique (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (q : Fin Q) (a : Variants.C1.Event (Fin M)) :
    Set.InjOn (label tr q) ↑(inbox tr q a) := by
  intro i hi j hj
  exact LocalName.address_injective (tr.certified q).valid
    ((tr.idx q).state.hist.sub a.author hi) ((tr.idx q).state.hist.sub a.author hj)

theorem body (mem : i ∈ inbox tr q a) (pub : tr.Posted b u)
    (rank : (tr.idx b).state.hist.rank = i) :
    oldPackets (W.pk z) List.ofFn tr q a.author i =
      represent (W.pk z) List.ofFn (tr.patch b) := by
  have seen := (tr.idx q).state.hist.sub a.author mem
  rw [tr.old] at seen
  obtain ⟨k,_,earlier,eq,_,raw,_⟩ := Recover.from_history tr q q.val q.isLt.le i seen
  have left := tr.birth pub
  have right := tr.birth earlier
  rw [rank] at left
  rw [eq] at right
  have same := Option.some.inj (right.symm.trans left)
  rw [oldPackets_eq _ _ tr mem,raw,same]

theorem identifier (pub : tr.Posted b u) (earlier : b.val < q.val)
    (rank : (tr.idx b).state.hist.rank = i) (group auth : Word) :
    (Meta.cachePacket (Meta.message tr W b u key group auth)).id = .inl (label tr q i) := by
  change Sum.inl (Meta.causal tr b u).name = _
  rw [← Meta.causal_stable tr pub earlier q.isLt.le,label,tr.old]
  dsimp only [LocalName.header,Meta.original]
  rw [rank]

inductive Received (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (W : Wire P) (q : Fin Q) (a : Variants.C1.Event (Fin M)) (key : Code Word) :
    List (Gate.File M) → List ℕ → Prop where
  | nil : Received tr W q a key [] []
  | msg {i : ℕ} {b : Fin Q} {u : Variants.C1.Event (Fin M)} {vs : List (Gate.File M)} {is : List ℕ}
      (mem : i ∈ inbox tr q a) (pub : tr.Posted b u) (earlier : b.val < q.val)
      (rank : (tr.idx b).state.hist.rank = i) (group auth : Word)
      (rest : Received tr W q a key vs is) :
      Received tr W q a key ((Meta.message tr W b u key group auth,
        represent (W.pk z) List.ofFn (tr.patch b))::vs) (i::is)
  | note {vs : List (Gate.File M)} {is : List ℕ} (s : Ledger.State (Fin M)) (doc : Head.Note (Fin M) Unit)
      (group auth : Word) (rest : Received tr W q a key vs is) :
      Received tr W q a key ((Meta.attach s doc group auth,[])::vs) is

theorem Received.matches (got : Received tr W q a key vs is) :
    Gate.Matches (inbox tr q a) (label tr q)
      (oldPackets (W.pk z) List.ofFn tr q a.author) vs is := by
  induction got with
  | nil => exact .nil
  | msg mem pub earlier rank group auth _ ih =>
    exact .msg mem (identifier pub earlier rank group auth) (body mem pub rank).symm ih
  | note _ doc _ _ _ ih => exact .note (tag := (doc.signer,doc.seq)) rfl ih

theorem available (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A) (W : Wire P)
    (key : Code Word) (inside : ∀ i ∈ is, i ∈ inbox tr q a)
    (group : Word) (auth : ℕ → Word) : ∃ vs, Received tr W q a key vs is := by
  induction is with
  | nil => exact ⟨_,.nil⟩
  | cons i is ih =>
    obtain ⟨vs,rest⟩ := ih (fun j hj ↦ inside j (List.mem_cons_of_mem _ hj))
    have mem := inside i List.mem_cons_self
    have seen := (tr.idx q).state.hist.sub a.author mem
    rw [tr.old] at seen
    obtain ⟨b,lt,pub,rank,_⟩ := Recover.from_history tr q q.val q.isLt.le i seen
    exact ⟨_,.msg mem pub lt rank group (auth i) rest⟩

end TraceGate

end BeeKEMVariants.Dynamic.D1Wire.Paged
