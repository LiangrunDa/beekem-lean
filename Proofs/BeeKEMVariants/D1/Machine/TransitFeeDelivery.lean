module

public import Proofs.BeeKEMVariants.D1.Machine.TransitFee

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Fee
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

variable {n l : ℕ}

variable {src : Fin (m z+1)} {c : ℕ}

def AckSpec (S : Setup P bits) (W : Wire P)
    (tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A))
    (i : Fin (q z+1)) (src : Fin (m z+1)) (c : ℕ) (d : Fin (m z+1))
    (reply : Reply (m z+1) (P z).PK (P z).SK (Bits (bits z))) (extra : Word) :=
  label extra = pair (encUnary src.val) (encUnary d.val) ∧
  (requestCode (.deliver src c d)).length =
    2*src.val + d.val + 2*(encNat c).length + 17 ∧
  match Ledger.delivery (tr.idx i).state src c d with
  | none =>
    status extra = [false] ∧ serial extra = [] ∧ frame extra = [] ∧
    reply = .denied ∧ (D1Port.replyCode S W z reply).length = 3
  | some j =>
    status extra = [true] ∧ serial extra = encNat c ∧
    Head.LocalName.address (tr.idx i).state j = (src,c) ∧
    0 < c ∧ c ≤ j+2 ∧ reply = .delivered j ∧
    (D1Port.replyCode S W z reply).length = j+9

theorem delivered (h : Routing.Correct I g (Program.relay tag) x y v X tr p i)
    (cmd : tr.cmd i = .inr (.deliver src c d)) :
    AckSpec S W tr i src c d (Send.raw tr i) (Play.state tr (i.val+1)).1.2 := by
  have ⟨who,seen,num,data,_⟩ := unpacked (observed h cmd)
  refine ⟨who.trans (scheduled _),request_size _ _ _,?_⟩
  have key : (tr.idx i).plan (tr.cmd i) =
      (Ledger.delivery (tr.idx i).state src c d).elim .deny (.receive d) := by
    rw [cmd,Stage.Index.plan,Ledger.plan]
  cases hit : Ledger.delivery (tr.idx i).state src c d with
  | none =>
    rw [hit] at key
    change (tr.idx i).plan (tr.cmd i) = .deny at key
    have bad : accepted ((tr.idx i).plan (tr.cmd i)) = false := by rw [key]; rfl
    have none : ∀ e, ¬ tr.Posted i e := by
      intro e
      rw [Trace.Posted,Stage.Index.event,key]
      simp
    have quiet : ∀ u j, ¬Send.received tr i u j := by
      intro u j
      rw [Send.received,key]
      simp
    have denied : Send.raw tr i = .denied := by
      rw [Send.raw,response]
      unfold Trace.idx at key
      rw [key,cmd]
      all_goals simp [cmd]
    rw [denied]
    exact ⟨by rw [seen,bad],num.trans (Routing.declined bad S W _),
      data.trans (h.silent none quiet),rfl,(receipt_size 0).2⟩
  | some j =>
    rw [hit] at key
    change (tr.idx i).plan (tr.cmd i) = .receive d j at key
    obtain ⟨u,c',eq,_,addr,pos,bound,number⟩ :=
      Routing.requested (S:=S) (W:=W) cmd key
    obtain ⟨rfl,rfl,_⟩ := Request.deliver.inj eq
    have received : Send.raw tr i = .delivered j := by
      rw [Send.raw,response]
      unfold Trace.idx at key
      rw [key]
      all_goals simp [cmd]
    rw [received]
    exact ⟨by rw [seen,key]; rfl,num.trans number,addr,pos,bound,rfl,(receipt_size j).1⟩

theorem requested (h : Routing.Match I g (Program.relay tag) V k w u x y clock X p J) :
    let tr := Routing.witness (W:=W) g (Program.relay tag) V k u x y X p J
    tr.cmd i = .inr (.deliver src c d) →
      let out := Routing.sessionCall I g (Program.relay tag) V k w u x y clock X p J i
        (.deliver src c d)
      AckSpec S W tr i src c d out.reply.1 out.reply.2 := by
  intro tr cmd
  dsimp only
  obtain ⟨_,reply,ok⟩ := h.step i (.deliver src c d) cmd
  rw [reply]
  exact delivered ok cmd

end Fee
end BeeKEMVariants.Dynamic.D1Transit
