module

public import Proofs.BeeKEMVariants.D1.Stream.Outgoing
public import Proofs.BeeKEMVariants.D1.Paths.ReadWireUniform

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
variable {i : ℕ} {b : Fin Q} {y : Fin M}
open D1Access

def Handed (p : Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (q : Fin Q) (a : Variants.C1.Event (Fin M)) (y : Fin M) (i : ℕ) (b : Fin Q)
    (f : Codec.Field key) (group auth : Word) (v : Paged.Result Q) : Prop :=
  let header := Meta.message tr W q a key group auth
  (∀ user : Fin M, v.out.sent.signed = Meta.signed user header) ∧
  D1ReadWire.Parsed f (bits z) header v.out.sent.bytes
    (D1ReadWire.expected tr W (b.val+1) i b) ∧
  ∀ order, Schedule tr y order (b.val+1) → ∀ window check,
    D1ReadWire.Complete p tr y order b q i window f header v.out.sent.bytes check

theorem hand {f : Codec.Field key}
    (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (raw : key.raw = id) (ok : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1))
    (pos : 0 < key.width + bits z)
    (hit : (tr.idx b).plan (tr.cmd b) = .receive y i)
    (past : (tr.idx b).state.hist.dag.past i ⊆ (tr.idx b).state.hist.inbox y)
    (birth : Origin tr (b.val+1) i q)
    (send : Paged.Publication p x d k w clock u tr X q
      ((tr.base (b.val+1)).state.hist.event i) is key group auth mem v) :
    Handed p tr q ((tr.base (b.val+1)).state.hist.event i) y i b f group auth v := by
  have parsed := D1ReadWire.actual p tr f ordinary honest raw ok pos birth b group auth
  have wire := congrArg Work.value send.frame.frame.work
  dsimp only [Engine.Sent.work] at wire
  dsimp only at parsed
  rw [← wire] at parsed
  exact ⟨fun _ ↦ send.frame.frame.signed,parsed,fun _ sched ↦
    D1ReadWire.complete p tr ordinary honest hit past sched birth parsed⟩
end Charge

end BeeKEMVariants.Dynamic.Stream
end
