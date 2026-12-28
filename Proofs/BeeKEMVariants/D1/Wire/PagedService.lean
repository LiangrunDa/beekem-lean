module

public import Proofs.BeeKEMVariants.D1.Wire.PagedRun

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

open ScalarTransfer.KeyLaw UniformEntry Birth
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    {mem : PublicRAM} {is : List ℕ} {e : ℕ → Fin Q} {key : Code Word}
    {X : Embedding.Draws S z (Q*(M+1))} {I : Addr Q M → Bits (bits z)}
    {d : Client M Word Word Word A}
    {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
    {p : Frontier.Inputs S W m t r} {x : Fin M} {k : ℕ}
    {w : ℕ → Bool} {clock : Fin Q → Bits (bits z)} {u : Fin Q → ℕ → Bool}

structure Publication (p : Frontier.Inputs S W m t r) (x : Fin M) (d : Client M Word Word Word A)
    (k : ℕ) (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (X : Embedding.Draws S z (Q*(M+1))) (q : Fin Q) (a : Variants.C1.Event (Fin M))
    (is : List ℕ) (key : Code Word) (group auth : Word) (mem : PublicRAM) (v : Result Q) :
    Prop where
  frame : Served p x d k w clock u tr X q a (number q (first is)) key group auth v.out
  same : v.out.sent.exec.result.val.patch = represent (W.pk z) List.ofFn (tr.patch q)
  layout : Layout (append M (catalog M (oldPackets (W.pk z) List.ofFn tr q a.author) is)
    v.out.sent.exec.result.val.patch).val v.state
  next : v.state.heads = mem.heads+1
  opened : v.state.used = mem.used+(2*v.out.sent.exec.result.val.patch.length+3)
  saved : ∀ o, (v.state.read M mem.heads o).val = v.out.sent.exec.result.val.patch.lookup o
  prior : ∀ i < mem.heads, ∀ o, (v.state.read M i o).val = (mem.read M i o).val
  time : ∀ extra : ℕ, v.paid extra ≤ 4*v.out.sent.exec.stop +
    (5900+3*extra)*v.out.sent.bytes.length + 64*height (select tr q a (number q (first is)))

theorem service (f : Codec.Field key) (wit : Stream.Witness p x c d k w clock u X I)
    (sim : Stream.Simulates S W z c d)
    (pub : (Play.actual z x c X k (Play.threshold Q M false) I).Posted q a)
    (all : is.toFinset = inbox (Play.actual z x c X k (Play.threshold Q M false) I) q a)
    (stored : Layout (catalog M (Stream.old (Stream.sampled p d x k w clock u q.val).pub a.author)
      is) mem)
    (valid : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1))
    (pos : 0 < key.width + bits z) (group auth : Word) :
    let tr := Play.actual z x c X k (Play.threshold Q M false) I
    let src := select tr q a (number q (first is))
    ∃ room : mem.heads < Q,
      let v := submit p.program z (S.pairs z).length (bits z) mem a.row.isSome room
        src (u q) x f (Meta.record tr q a 0) group auth
      Publication p x d k w clock u tr X q a is key group auth mem v := by
  let tr := Play.actual z x c X k (Play.threshold Q M false) I
  let e := number q (first is)
  rw [(wit.prefixes q.val q.isLt.le).old_packets] at stored
  obtain ⟨slots,now,resident⟩ := visible (W.pk z) List.ofFn tr pub all
  have index : (e (tr.idx q).state.hist.rank).val = mem.heads := now.trans stored.heads.symm
  have room : mem.heads < Q := index ▸ (e (tr.idx q).state.hist.rank).isLt
  let v := submit p.program z (S.pairs z).length (bits z) mem a.row.isSome room
    (select tr q a e) (u q) x f (Meta.record tr q a 0) group auth
  have good : Served p x d k w clock u tr X q a e key group auth v.out := by
    have loaded : Loaded (W.pk z) List.ofFn tr q a e (bank M mem) := by
      rw [bank_eq stored]
      exact resident
    have h := Engine.service f wit sim pub slots loaded valid pos group auth
    dsimp only at h
    have eq : e (tr.idx q).state.hist.rank = ⟨mem.heads,room⟩ := Fin.ext index
    dsimp only [e,tr] at eq
    rw [eq] at h
    exact h
  have patch : v.out.sent.exec.result.val.patch = represent (W.pk z) List.ofFn (tr.patch q) := by
    rw [good.value,wit.published sim pub]
    rfl
  have ok : Supported M v.out.sent.exec.result.val.patch := by
    rw [patch]
    exact actual (W.pk z) List.ofFn tr pub
  obtain ⟨layout,heads,used,read,stable⟩ := saved stored ok
  refine ⟨room,good,patch,layout,heads,used,read,stable,?_⟩
  apply charged (v := v) good.time (size_bound pub valid pos good)
  dsimp only [v,submit]
  rw [(RAM.attach_cost ..).2.2]

end BeeKEMVariants.Dynamic.D1Wire.Paged
