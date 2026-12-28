module

public import Proofs.BeeKEMVariants.D1.Wire.EnginePrepare

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

open ScalarTransfer.KeyLaw UniformEntry Birth
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    {bank : Bank Q} {e : ℕ → Fin Q} {key : Code Word}
    {X : Embedding.Draws S z (Q*(M+1))} {I : Addr Q M → Bits (bits z)}
    {d : Client M Word Word Word A}
    {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
    {p : Frontier.Inputs S W m t r} {x : Fin M} {k : ℕ}
    {w : ℕ → Bool} {clock : Fin Q → Bits (bits z)} {u : Fin Q → ℕ → Bool}

structure Entry (Q : ℕ) where
  tree : Prepared Q
  sent : Sent
  ticks : ℕ

def serve (C : Local) (z n b : ℕ) (bank : Bank Q) (live : Bool) (now : Fin Q) (src : Feed Q)
    (u : ℕ → Bool) (x : Fin M) (f : Codec.Field key) (h : Meta.Record (Fin M))
    (group auth : Word) : Entry Q :=
  let v := prepare M now src
  let s := send C z n b bank live v.input u x f h group auth
  ⟨v,s,v.ticks+s.ticks+8⟩

structure Served (p : Frontier.Inputs S W m t r) (x : Fin M) (d : Client M Word Word Word A)
    (k : ℕ) (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (X : Embedding.Draws S z (Q*(M+1))) (q : Fin Q) (a : Variants.C1.Event (Fin M))
    (e : ℕ → Fin Q) (key : Code Word) (group auth : Word) (o : Entry Q) : Prop where
  size : o.tree.size = (tr.frame q).n
  root : o.tree.root = localTree tr.flags e (tr.frame q) 1
  value : o.sent.exec.result.val = raw (Stream.emittedAt p d x k w clock u q).value
  work : asWork (bits z) o.sent.exec.result = Stream.emittedAt p d x k w clock u q
  issued : Stream.dispatch p d x k w clock u key group auth q = some o.sent.work
  frame : Framed x (S.pairs z).length (bits z) key.width (tr.frame q).dirty.card
    a.row.isSome (Meta.message tr W q a key group auth)
    (Meta.submit p tr X q a key group auth) o.sent
  time : o.ticks ≤ 4*o.sent.exec.stop + 5700*o.sent.bytes.length + 64*height (select tr q a e)

theorem service (f : Codec.Field key) (wit : Stream.Witness p x c d k w clock u X I)
    (sim : Stream.Simulates S W z c d)
    (pub : (Play.actual z x c X k (Play.threshold Q M false) I).Posted q a)
    (slots : Slots (Play.actual z x c X k (Play.threshold Q M false) I) q a e)
    (loaded : Loaded (W.pk z) List.ofFn (Play.actual z x c X k (Play.threshold Q M false) I)
      q a e bank)
    (valid : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1))
    (pos : 0 < key.width + bits z) (group auth : Word) :
    let tr := Play.actual z x c X k (Play.threshold Q M false) I
    let src := select tr q a e
    let o := serve p.program z (S.pairs z).length (bits z) bank a.row.isSome
      (e (tr.idx q).state.hist.rank) src (u q) x f (Meta.record tr q a 0) group auth
    Served p x d k w clock u tr X q a e key group auth o := by
  let tr := Play.actual z x c X k (Play.threshold Q M false) I
  obtain ⟨size,root,data,time⟩ := prepare_eq tr pub e
  obtain ⟨v,h,dst,fr⟩ := dispatch f wit sim pub slots loaded valid group auth
  dsimp only [serve]
  rw [data]
  refine ⟨size,root,v,h,dst,fr,?_⟩
  let message := Meta.message tr W q a key group auth
  have total := fr.linear pos
  have covered : (tr.frame q).dirty.card ≤ message.data.length+1 := by
    have cnt := Codec.count_le_data p tr (X := X) rfl rfl pub valid pos group auth
    rw [Codec.transmitted_count p tr rfl rfl pub] at cnt
    exact (Nat.le_add_right _ _).trans cnt
  have len : message.data.length+2 ≤ (Meta.encode x message).length := by
    rw [Meta.length_exact,Meta.contextBits,Meta.width]
    omega
  have bytes := (congrArg Work.value fr.work).trans (Meta.submit_eq p tr rfl rfl pub key group auth)
  rw [← show _ = Meta.encode x message from bytes] at len
  dsimp only [Sent.work,tr] at time len covered ⊢
  omega

end BeeKEMVariants.Dynamic.D1Wire.Engine
