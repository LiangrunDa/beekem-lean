module

public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingVerified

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
open D1Logic

def names (Q : ℕ) (w : Word) (j d : ℕ) :=
  (Counts.delta (slice Q w j) (box w d)).map (Counts.address w)

def need (Q : ℕ) (w req : Word) : List Word :=
  if Inspect.qTag req = 7 then
    let idx := D1Logic.delivery Q w (uid req) (param req) (recipient req)
    if hasEvent idx then names Q w (foundId idx) (recipient req) else []
  else []

section Time
variable {X : Type} {e : X ↪ Word} {w req : X → Word} {Q j d : X → ℕ}

@[fun_prop] theorem names_time (hq : ComputableInPolyTime Q e encUnary)
    (hw : ComputableInPolyTime w e encBits) (hj : ComputableInPolyTime j e encUnary)
    (hd : ComputableInPolyTime d e encUnary) :
    ComputableInPolyTime (fun x ↦ names (Q x) (w x) (j x) (d x)) e (encList encBits) := by
  have p := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have ls := Counts.delta_time (slice_time hq hw hj) (box_time hw hd)
  exact mapWith (Counts.address_time (hw.comp p) i) id' ls

@[fun_prop] theorem need_time (hq : ComputableInPolyTime Q e encUnary)
    (hw : ComputableInPolyTime w e encBits) (hr : ComputableInPolyTime req e encBits) :
    ComputableInPolyTime (fun x ↦ need (Q x) (w x) (req x)) e (encList encBits) := by
  have d := recipient_time hr
  have idx := delivery_time hq hw (uid_time hr) (param_time hr) d
  exact ((Inspect.qTag_time hr).decide_eq' (.const 7)).ite_decide
    ((hasEvent_time idx).ite (names_time hq hw (foundId_time idx) d) (.const []))
    (.const [])
end Time

variable {M Q j : ℕ} {d : Fin (M+1)} {st : Ledger.State (Fin (M+1))}

def added (st : Ledger.State (Fin (M+1))) (j : ℕ) (d : Fin (M+1)) :=
  st.hist.dag.atEvent j \ st.hist.inbox d

def labels (st : Ledger.State (Fin (M+1))) (j : ℕ) (d : Fin (M+1)) :=
  (added st j d).sort.map (fun i ↦ Counts.name (Head.LocalName.address st i))

theorem names_eq (bound : st.hist.rank ≤ Q+2) (seen : j ∈ st.hist.seen)
    (d : Fin (M+1)) :
    names Q (Core.recorded Q st) j d.val = labels st j d := by
  have size := Small.view bound _ seen
  unfold names
  rw [Core.recorded,slice_code _ _ size,box_code,Counts.delta_value]
  apply List.map_congr_left
  intro i h
  rw [Finset.mem_sort] at h
  exact Counts.address_value st ((Small.slice _ size) i (Finset.mem_sdiff.mp h).1)

theorem need_eq (bound : st.hist.rank ≤ Q+2) (req : Request (Fin (M+1))) :
    need Q (Core.recorded Q st) (requestCode req) =
      match Ledger.plan st req with
      | .receive x i => labels st i x
      | _ => [] := by
  by_cases yes : Inspect.qTag (requestCode req) = 7
  · obtain ⟨u,c,x,rfl⟩ : ∃ u c x, req = .deliver u c x := by
      cases req <;> simp [Inspect.qTag,requestCode,left_pair] at yes ⊢
    rw [need,ite_eq_left yes]
    simp only [requestCode,uid,param,D1Logic.recipient,left_pair,right_pair,size_unary,
      Core.recorded,delivery_value bound,Ledger.plan,hasEvent_value,foundId_value]
    cases got : Ledger.delivery st u c x with
    | none => rfl
    | some i =>
      exact names_eq bound (Ledger.index_sound (Ledger.delivery_iff.mp got).1).1 x
  rw [need,ite_eq_right yes]
  cases h : Ledger.plan st req with
  | receive x i =>
    obtain ⟨u,c,rfl,_⟩ := (Ledger.receive_origin h).1
    exact absurd (show Inspect.qTag (requestCode (.deliver u c x)) = 7 from rfl) yes
  | _ => rfl

variable {α β γ A : Type} {tr : Trace Q (M+1) α β γ A}
    {i : Fin Q} {req : Request (Fin (M+1))}

theorem need_success (cmd : tr.cmd i = .inr req) (got : Send.received tr i d j) :
    need Q (Core.recorded Q (tr.idx i).state) (requestCode req) =
      labels (tr.idx i).state j d := by
  rw [Send.received,cmd,Stage.Index.plan] at got
  rw [need_eq (sized_idx tr i).2.le,got]

theorem delivery_inbox (cmd : tr.cmd i = .inr req) (got : Send.received tr i d j) :
    (tr.base (i.val+1)).state.hist.inbox d \ (tr.idx i).state.hist.inbox d =
      added (tr.idx i).state j d := by
  rw [Send.received,cmd,Stage.Index.plan] at got
  rw [tr.ending,Trace.after,cmd]
  change (Ledger.step (tr.idx i).state req).hist.inbox d \ _ = _
  rw [(Ledger.receive_origin got).2.2.2.2.2,added]
  ext w
  simp only [Finset.mem_sdiff,Finset.mem_union]
  tauto

end Routing
end BeeKEMVariants.Dynamic.D1Transit
