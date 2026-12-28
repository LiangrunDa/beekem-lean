module

public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingEvaluate

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Routing

open Stage Feedback D1Wire

variable {z M Q : ℕ} {A : Type} {p : ℕ → ℕ}
    {i : Fin (q z+1)} {req : Request (Fin (m z+1))}
    {I : Inputs S W m q r} {g : Labels} {a : Program}
    {x : Bits (s z)} {y : Bits (t z)}
    {v : Live.Wide.Select.Meter.Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A}
    {X : Side.Supply S q m z}
    {tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A)}

variable {d : Fin (m z+1)} {j : ℕ}

variable {B : ℕ → Type} {V : Side.Family P bits m r B}
    {k : ℕ} {w : ℕ → Bool} {u : Bits (r z)} {clock : Side.Clock bits q z}
    {J : Birth.Addr (q z+1) (m z+1) → Bits (bits z)}

variable {tag : Labels}

def unpack (extra : Word) := right (right (left (right extra)))

theorem unpack_time : ComputableInPolyTime unpack encBits encBits :=
  right_time (right_time (left_time (right_time id')))

theorem Correct.unpack_eq (ok : Correct I g (Program.relay tag) x y v X tr p i)
    (cmd : tr.cmd i = .inr req) :
    unpack (Play.state tr (i.val+1)).1.2 = history S W true tr (i.val+1) := by
  rw [unpack,ok.observed,history_next S W true tr cmd,log,Program.relay_eq]
  simp only [left_pair,right_pair]

theorem Match.release (h : Match I g (Program.relay tag) V k w u x y clock X p J) :
    let tr := witness (W:=W) g (Program.relay tag) V k u x y X p J
    tr.cmd i = .inr req →
      let out := sessionCall I g (Program.relay tag) V k w u x y clock X p J i req
      unpack out.reply.2 = history S W true tr (i.val+1) := by
  intro tr cmd
  dsimp only
  obtain ⟨_,reply,ok⟩ := h.step i req cmd
  rw [reply]
  exact ok.unpack_eq cmd

theorem Match.indices (h : Match I g (Program.relay tag) V k w u x y clock X p J)
    (fit : Send.fits S W p) :
    let tr := witness (W:=W) g (Program.relay tag) V k u x y X p J
    tr.cmd i = .inr req → Send.received tr i d j →
      let out := sessionCall I g (Program.relay tag) V k w u x y clock X p J i req
      inspect (q z+1) tr.anchor i.val (unpack out.reply.2) =
        ((tr.base (i.val+1)).state.hist.inbox d \ (tr.idx i).state.hist.inbox d).sort.map
          (fun l ↦ Counts.name (Head.LocalName.address (tr.idx i).state l)) := by
  intro tr cmd got
  dsimp only
  rw [h.release cmd]
  exact (h.aligned fit).active cmd got

end Routing
end BeeKEMVariants.Dynamic.D1Transit
