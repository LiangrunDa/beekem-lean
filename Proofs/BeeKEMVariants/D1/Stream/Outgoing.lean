module

public import Proofs.BeeKEMVariants.D1.Stream.SendBound

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

namespace Charge
open D1Wire D1Wire.Meta ScalarTransfer.KeyLaw UniformEntry
variable {α β γ : Type} {q : Fin Q} {a : Variants.C1.Event (Fin M)}

variable {d : Client M Word Word Word A}
    {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
    {p : Inputs S W m t r} {x : Fin M} {k : ℕ}
    {w : ℕ → Bool} {clock : Fin Q → Bits (bits z)} {u : Fin Q → ℕ → Bool}
    {X : Embedding.Draws S z (Q*(M+1))} {I : Addr Q M → Bits (bits z)}
    {tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A}
    {mem : Paged.PublicRAM} {is : List ℕ} {key : Code Word}
    {group auth : Word} {v : Paged.Result Q}

structure Outgoing (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (q : Fin Q) (a : Variants.C1.Event (Fin M)) (key : Code Word)
    (group auth : Word) (seed : ℕ) (mem : Paged.PublicRAM) (v : Paged.Result Q) : Prop where
  written : v.out.sent.bytes.length = fullPrice tr q a key group auth
  localEdit : let N := (tr.frame q).n
    ¬forked tr q a → SendBound v mem (2*Nat.clog 2 (N+1)) seed (bits z)
      (capacity M q.val key.width (bits z) 22 (2*Nat.clog 2 (N+1)) a.row.isSome group auth)
      (Nat.clog 2 (N+2)) a.row.isSome
  rebuild : let N := (tr.frame q).n
    SendBound v mem (N-1) seed (bits z)
      (capacity M q.val key.width (bits z) (25+5*peak tr q a) (N-1) a.row.isSome group auth)
      (Nat.clog 2 (N+2)) a.row.isSome
  session : let N := (tr.frame q).n
    a.row.isSome →
      (¬forked tr q a → SendBound v mem (Nat.clog 2 N) seed (bits z)
        (capacity M q.val key.width (bits z) 22 (Nat.clog 2 N) true group auth)
        (Nat.clog 2 (N+2)) true) ∧
      SendBound v mem (N-1) seed (bits z)
        (capacity M q.val key.width (bits z) (25+5*N) (N-1) true group auth)
        (Nat.clog 2 (N+2)) true

theorem outgoing (pub : tr.Posted q a)
    (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1))
    (send : Paged.Publication p x d k w clock u tr X q a is key group auth mem v) :
    Outgoing tr q a key group auth (S.pairs z).length mem v := by
  have all := send_bound pub ordinary honest ok send (factors_peak tr pub) (frame_cost tr pub).2.1
  refine ⟨?_,?_,all,?_⟩
  · exact (congrArg (fun x ↦ x.value.length) send.frame.frame.work).trans
      (length_submit p tr ordinary honest pub ok group auth)
  · intro N single
    exact send_bound pub ordinary honest ok send (factors_sequential tr pub single)
      (sequential_dirty tr pub single).1
  intro N live
  refine ⟨fun single ↦ ?_,?_⟩
  · have res := send_bound pub ordinary honest ok send (factors_sequential tr pub single)
      ((sequential_dirty tr pub single).2 live)
    rwa [live] at res
  · rwa [live,peak_live tr pub live] at all
end Charge

end BeeKEMVariants.Dynamic.Stream
end
