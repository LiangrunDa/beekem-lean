module

public import Proofs.BeeKEMVariants.D1.Machine.TransitCorrect

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

open Stage Feedback

variable {z M Q : ℕ} {A : Type} {p : ℕ → ℕ}
    {i : Fin (q z+1)} {req : Request (Fin (m z+1))}
    {I : Inputs S W m q r} {visible : Bool} {g : Labels} {a : Program}
    {x : Bits (s z)} {y : Bits (t z)}
    {v : Live.Wide.Select.Meter.Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A}
    {X : Side.Supply S q m z}
    {tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A)}

def accepted {U : Type} : Ledger.Decision U → Bool
  | .receive _ _ => true
  | _ => false

theorem ack_response (S : Setup P bits) (W : Wire P) (z : ℕ)
    (d : Stage.Public Q M (P z).PK (Bits (bits z))) (cmd : Command M)
    (packet : Patch (P z).PK (Bits (bits z))) (held : Held (P z).SK)
    (word : Option (Bits (bits z))) :
    ack true (D1Port.replyCode S W z (response d cmd packet held word)) =
      [accepted (d.idx.plan cmd)] := by
  rw [acknowledged]
  dsimp only [response]
  cases d.idx.plan cmd with
  | deny =>
    cases cmd with
    | inl _ => rfl
    | inr req => cases req <;> rfl
  | _ => rfl

def privateCall {U : Type} : Request U → Prop
  | .compromise _ | .challenge .. | .reveal .. => True
  | _ => False

theorem private_plan {req : Request (Fin M)} (secret : privateCall req)
    (idx : Stage.Index Q M) :
    idx.event (.inr req) = none ∧ accepted (idx.plan (.inr req)) = false := by
  simp only [Stage.Index.event,Stage.Index.plan]
  cases req with
  | challenge u c | reveal u c =>
    simp only [Ledger.plan]
    cases Ledger.fetch idx.state u c <;> exact ⟨rfl,rfl⟩
  | compromise _ => exact ⟨rfl,rfl⟩
  | _ => contradiction

theorem private_schedule (secret : privateCall req) (visible : Bool) :
    schedule visible (requestCode req) = [] := by
  cases visible
  · rfl
  rw [scheduled]
  cases req <;> first | rfl | contradiction

theorem Correct.private_quiet (ok : Correct I visible g a x y v X tr p i)
    (cmd : tr.cmd i = .inr req) (secret : privateCall req) :
    sent tr i = [] ∧ history S W visible tr (i.val+1) =
      entry [] (pair [] (if visible then [false] else [])) (history S W visible tr i.val) := by
  obtain ⟨no,denied⟩ := private_plan secret (tr.idx i)
  have quiet : sent tr i = [] := by
    apply ok.silent
    · intro e posted
      rw [Trace.Posted,cmd,no] at posted
      contradiction
    intro u j got
    rw [Send.received,cmd] at got
    rw [got] at denied
    contradiction
  refine ⟨quiet,?_⟩
  rw [history_next S W visible tr cmd,quiet,log,private_schedule secret,packet]
  cases visible
  · rfl
  rw [Send.raw,ack_response,cmd]
  change entry [] (pair [] [accepted ((tr.idx i).plan (.inr req))]) _ = _
  rw [denied]
  rfl

theorem arrival {u w : Fin (m z+1)} {c : ℕ}
    (cmd : tr.cmd i = .inr (.deliver u c w)) (S : Setup P bits) (W : Wire P) :
    history S W true tr (i.val+1) =
      entry (pair (encUnary u.val) (encUnary w.val))
        (pair (sent tr i) [accepted ((tr.idx i).plan (tr.cmd i))])
        (history S W true tr i.val) := by
  rw [history_next S W true tr cmd,log,scheduled,packet,Send.raw,ack_response]
  rfl

theorem frame_only (cmd : tr.cmd i = .inr req) (S : Setup P bits) (W : Wire P) :
    history S W false tr (i.val+1) =
      entry [] (pair (sent tr i) []) (history S W false tr i.val) := by
  rw [history_next S W false tr cmd]
  rfl

end BeeKEMVariants.Dynamic.D1Transit
