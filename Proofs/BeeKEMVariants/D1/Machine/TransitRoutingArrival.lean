module

public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingCorrect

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

open Stage Feedback

variable {z M Q : ℕ} {A : Type} {p : ℕ → ℕ}
    {i : Fin (q z+1)} {req : Request (Fin (m z+1))}
    {I : Inputs S W m q r} {g : Labels} {a : Program}
    {x : Bits (s z)} {y : Bits (t z)}
    {v : Live.Wide.Select.Meter.Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A}
    {X : Side.Supply S q m z}
    {tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A)}

variable {d : Fin (m z+1)} {j : ℕ}

theorem requested (cmd : tr.cmd i = .inr req) (got : Send.received tr i d j) :
    ∃ u c, req = .deliver u c d ∧
      (tr.idx i).state.index u c = some j ∧
      Head.LocalName.address (tr.idx i).state j = (u,c) ∧
      0 < c ∧ c ≤ j+2 ∧ number S W tr i req = encNat c := by
  have hit := got
  rw [Send.received,cmd,Stage.Index.plan] at hit
  obtain ⟨u,c,rfl,found⟩ := (Ledger.receive_origin hit).1
  obtain ⟨pos,bound⟩ := name_bound found
  refine ⟨u,c,rfl,found,((Head.LocalName.address_iff (tr.certified i).valid).mp found).2,
    pos,bound,?_⟩
  have raw : Send.raw tr i = .delivered j := by
    rw [Send.raw,cmd,response]
    unfold Send.received Trace.idx at got
    rw [cmd] at got
    rw [got]
    all_goals simp
  rw [number,raw]
  exact counter_eq bound

theorem declined (no : accepted ((tr.idx i).plan (tr.cmd i)) = false) (S : Setup P bits)
    (W : Wire P) (req : Request (Fin (m z+1))) :
    number S W tr i req = [] := by
  apply counter_declined
  rw [Send.raw,ack_response]
  exact congrArg (fun b ↦ [b]) no

theorem Correct.arrived (ok : Correct I g a x y v X tr p i)
    (cmd : tr.cmd i = .inr req) (got : Send.received tr i d j) :
    ∃ u c, req = .deliver u c d ∧
      Head.LocalName.address (tr.idx i).state j = (u,c) ∧ 0 < c ∧ c ≤ j+2 ∧
      right (sent tr i) = encNat c ∧
      history S W true tr (i.val+1) =
        entry (pair (encUnary u.val) (encUnary d.val))
          (pair (pair (frame tr i) (encNat c)) [true]) (history S W true tr i.val) := by
  obtain ⟨u,c,rfl,_,name,pos,bound,eq⟩ := requested (S:=S) (W:=W) cmd got
  refine ⟨u,c,rfl,name,pos,bound,?_,?_⟩
  · rw [ok.wrapped _ cmd,right_pair,eq]
  rw [arrival cmd,ok.wrapped _ cmd,eq]
  unfold Send.received at got
  rw [got]
  rfl

theorem Correct.private_quiet (ok : Correct I g a x y v X tr p i)
    (cmd : tr.cmd i = .inr req) (secret : privateCall req) :
    sent tr i = pair [] [] ∧ history S W true tr (i.val+1) =
      entry [] (pair (pair [] []) [false]) (history S W true tr i.val) := by
  obtain ⟨no,denied⟩ := private_plan secret (tr.idx i)
  rw [←cmd] at no denied
  have quiet : frame tr i = [] := by
    apply ok.silent
    · intro e posted
      rw [Trace.Posted,no] at posted
      contradiction
    intro u j got
    unfold Send.received at got
    rw [got] at denied
    contradiction
  have empty : sent tr i = pair [] [] := by
    rw [ok.wrapped _ cmd,quiet,declined denied]
  refine ⟨empty,?_⟩
  rw [history_next S W true tr cmd,empty,log,private_schedule secret,packet]
  rw [Send.raw,ack_response]
  change entry [] (pair _ [accepted ((tr.idx i).plan (tr.cmd i))]) _ = _
  rw [denied]

end Routing
end BeeKEMVariants.Dynamic.D1Transit
