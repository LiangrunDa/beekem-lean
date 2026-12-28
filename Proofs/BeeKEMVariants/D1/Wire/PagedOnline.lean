module

public import Proofs.BeeKEMVariants.D1.Wire.PagedCommit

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

open TraceGate

structure Online (p : Frontier.Inputs S W m t r) (x : Fin M) (d : Client M Word Word Word A)
    (k : ℕ) (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (X : Embedding.Draws S z (Q*(M+1))) (q : Fin Q) (a : Variants.C1.Event (Fin M))
    (is : List ℕ) (key : Code Word) (group auth : Word)
    (st : Gate.State M) (v : Result Q) : Prop where
  sent : Publication p x d k w clock u tr X q a is key group auth st.ram v
  committed :
    let next := Gate.commit st (Meta.record tr q a 0) v.state
    ∃ last, Gate.Ready (scope tr q a) (names tr q) (extended tr W q a)
      (is++[(tr.idx q).state.hist.rank]) last next.val
  fee : ∀ extra : ℕ,
    v.paid extra + (Gate.commit st (Meta.record tr q a 0) v.state).ticks ≤
      4*v.out.sent.exec.stop + (6000+3*extra)*v.out.sent.bytes.length +
        64*height (select tr q a (number q (first is)))

def Request (p : Frontier.Inputs S W m t r) (x : Fin M) (d : Client M Word Word Word A)
    (k : ℕ) (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (X : Embedding.Draws S z (Q*(M+1))) (q : Fin Q) (a : Variants.C1.Event (Fin M))
    (is : List ℕ) (f : Codec.Field key)
    (group auth : Word) (st : Gate.State M) :=
  let src := select tr q a (number q (first is))
  ∃ room : st.ram.heads < Q,
    let v := submit p.program z (S.pairs z).length (bits z) st.ram a.row.isSome room
      src (u q) x f (Meta.record tr q a 0) group auth
    Online p x d k w clock u tr X q a is key group auth st v

theorem online (f : Codec.Field key) (wit : Stream.Witness p x c d k w clock u X I)
    (sim : Stream.Simulates S W z c d)
    (pub : (Play.actual z x c X k (Play.threshold Q M false) I).Posted q a)
    (all : is.toFinset = inbox (Play.actual z x c X k (Play.threshold Q M false) I) q a)
    {st : Gate.State M} {s : Directory.Archive M Unit}
    (ready :
      let tr := Play.actual z x c X k (Play.threshold Q M false) I
      Gate.Ready (scope tr q a) (names tr q) (extended tr W q a) is s st)
    (valid : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1))
    (pos : 0 < key.width + bits z) (group auth : Word) :
    Request p x d k w clock u (Play.actual z x c X k (Play.threshold Q M false) I)
      X q a is f group auth st := by
  let tr := Play.actual z x c X k (Play.threshold Q M false) I
  have old := ready.ram
  rw [catalog_eq all,← (wit.prefixes q.val q.isLt.le).old_packets] at old
  obtain ⟨room,ok⟩ := service f wit sim pub all old valid pos group auth
  let v := submit p.program z (S.pairs z).length (bits z) st.ram a.row.isSome room
    (select tr q a (number q (first is))) (u q) x f (Meta.record tr q a 0) group auth
  change Publication p x d k w clock u tr X q a is key group auth st.ram v at ok
  obtain ⟨post,cost⟩ := fresh_commit pub all ready ok.same key group auth x
  refine ⟨room,ok,⟨_,post⟩,?_⟩
  intro extra
  have encoded : v.out.sent.bytes = Meta.encode x (Meta.message tr W q a key group auth) :=
    (congrArg Work.value ok.frame.frame.work).trans (Meta.submit_eq p tr rfl rfl pub key group auth)
  change (Gate.commit st (Meta.record tr q a 0) v.state).ticks ≤
    77*(Meta.encode x (Meta.message tr W q a key group auth)).length at cost
  rw [← encoded] at cost
  apply (Nat.add_le_add (ok.time extra) cost).trans
  change _ ≤ 4*v.out.sent.exec.stop + (6000+3*extra)*v.out.sent.bytes.length +
    64*height (select tr q a (number q (first is)))
  rw [Nat.add_mul,Nat.add_mul 6000]
  omega

end BeeKEMVariants.Dynamic.D1Wire.Paged
