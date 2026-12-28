module

public import Proofs.BeeKEMVariants.D1.Stream.TreeHeight
public import Proofs.BeeKEMVariants.D1.Wire.PagedService
public import Proofs.BeeKEMVariants.D1.Stream.UpdateBill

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

def cost (c : Counts) (gen derive mask session : ℕ) : ℕ :=
  c.pairs*gen + c.shares*derive + c.xors*mask + c.sessions*session

theorem cost_mono {a d : ℕ} (le : a ≤ d) (b : Bool) (gen derive mask session : ℕ) :
    cost (calls a b) gen derive mask session ≤ cost (calls d b) gen derive mask session := by
  simp only [cost,calls]
  gcongr

def demand (d seed word : ℕ) (b : Bool) : ℕ :=
  (3*d+2*b.toNat)*seed+b.toNat*word

theorem demand_mono {a d : ℕ} (le : a ≤ d) (seed word : ℕ) (b : Bool) :
    demand a seed word b ≤ demand d seed word b := by
  unfold demand
  gcongr

def time (d seed word len h : ℕ) (b : Bool)
    (extra gen derive mask session : ℕ) :=
  4*demand d seed word b + (5900+3*extra)*len + 64*h +
    cost (calls d b) gen derive mask session

structure SendBound (v : Paged.Result Q) (mem : Paged.PublicRAM)
    (d seed word len h : ℕ) (b : Bool) : Prop where
  bytes : v.out.sent.bytes.length ≤ len
  bits : v.out.sent.exec.stop ≤ demand d seed word b
  access : v.out.sent.exec.reads ≤ 2*d + b.toNat
  page : v.state.heads = mem.heads+1
  space : v.state.used ≤ mem.used+(2*(d+2*b.toNat)+3)
  cpu : ∀ extra gen derive mask session,
    v.paid extra + cost v.out.sent.exec.result.cost gen derive mask session ≤
      time d seed word len h b extra gen derive mask session
variable {d : Client M Word Word Word A}
    {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
    {p : Inputs S W m t r} {x : Fin M} {k : ℕ}
    {w : ℕ → Bool} {clock : Fin Q → Bits (bits z)} {u : Fin Q → ℕ → Bool}
    {X : Embedding.Draws S z (Q*(M+1))} {I : Addr Q M → Bits (bits z)}
    {tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A}
    {mem : Paged.PublicRAM} {is : List ℕ} {key : Code Word}
    {group auth : Word} {v : Paged.Result Q}

theorem send_bound (pub : tr.Posted q a)
    (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1))
    (send : Paged.Publication p x d k w clock u tr X q a is key group auth mem v)
    {coeff parents : ℕ} (hc : factors tr q a ≤ coeff)
    (hd : (tr.frame q).dirty.card ≤ parents) :
    SendBound v mem parents (S.pairs z).length (bits z)
      (capacity M q.val key.width (bits z) coeff parents a.row.isSome group auth)
      (Nat.clog 2 ((tr.frame q).n+2)) a.row.isSome := by
  have exactLen : v.out.sent.bytes.length = fullPrice tr q a key group auth :=
    (congrArg (fun x ↦ x.value.length) send.frame.frame.work).trans
      (length_submit p tr ordinary honest pub ok group auth)
  have byte := exactLen.trans_le (capacity_bound tr pub key group auth hc hd)
  have bits := send.frame.frame.tape.trans_le (demand_mono hd _ _ _)
  refine ⟨byte,bits,send.frame.frame.cache.trans ?_,send.next,?_,?_⟩
  · omega
  · rw [send.opened,send.frame.frame.packets]
    omega
  intro extra gen derive mask session
  unfold time
  rw [send.frame.frame.cost]
  apply Nat.add_le_add _ (cost_mono hd _ _ _ _ _)
  exact (send.time extra).trans (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 4 bits) (Nat.mul_le_mul_left _ byte))
    (Nat.mul_le_mul_left _ (tree_height tr pub _)))
end Charge

end BeeKEMVariants.Dynamic.Stream
end
