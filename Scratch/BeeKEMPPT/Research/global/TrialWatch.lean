import Scratch.BeeKEMPPT.Research.global.TrialFetch

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

def senderCode (W : Wire P) (z : ℕ) {M : ℕ} (v : Sender (P z) M) :=
  Fields.pair (unaryWord v.1.val) (treeCode W z v.2)

def watch (i : ℕ) (st req : Word) :=
  if (left req).length = 3 then
    if hasEvent (left st) then
      let g := right (left st)
      let u := (left (right req)).length
      let t := userTree treeBuilder g u
      if eventId g = i+1 ∧ treeMember u t = true then
        present (Fields.pair (unaryWord u) t)
      else absent
    else absent
  else absent

theorem watch_value (W : Wire P) (z : ℕ) {M Q : ℕ} (i : Wide.Slot Q)
    (s : Public.State (User M) (P z)) (req : Request (User M))
    (le : Public.boundary s.1 ≤ Q+2) :
    watch i.val (stateCode W z Q s) (requestCode req) =
      maybeCode (senderCode W z) (Record.Original.inspect i s req) := by
  rcases s with ⟨_|g,used⟩
  · cases req <;> rfl
  change g.rank ≤ Q+2 at le
  have proj : right (maybeCode (groupCode W z Q) (some g)) = groupCode W z Q g := right_pair _ _
  cases req with
  | update u =>
    simp only [watch, requestCode, left_pair, right_pair, TreeStack.size_unary,
      stateCode, hasEvent_code, Option.isSome_some, ite_true, proj, eventId_value,
      userTree_value treeBuilder W z Q g le, treeMember_value, Record.Original.inspect]
    split <;> rfl
  | _ => rfl

theorem watch_time {A : Type} {enc : A ↪ Word} {i : A → ℕ} {st req : A → Word}
    (hi : ComputableInPolyTime i enc encUnary) (hs : ComputableInPolyTime st enc encBits)
    (hr : ComputableInPolyTime req enc encBits) :
    ComputableInPolyTime (fun a ↦ watch (i a) (st a) (req a)) enc encBits := by
  have flag := hasEvent_time (left_time hs)
  have g := right_time (left_time hs)
  have u := length_bits.comp (left_time (right_time hr))
  have t := userTree_time treeBuilder g u
  have step := (eventId_time g).decide_eq' (unary_add' hi (.const 1))
  have good := decide_and step ((treeMember_time u t).decide_eq' (.const true))
  have tag := (length_bits.comp (left_time hr)).decide_eq' (.const 3)
  have old := present_time (pair_time (unaryWord_time u) t)
  exact tag.ite_decide (flag.ite (good.ite_decide old (.const absent)) (.const absent)) (.const absent)

#print axioms watch_value
#print axioms watch_time
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun
