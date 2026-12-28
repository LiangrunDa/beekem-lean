module

public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingBook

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

open Stage Feedback D1Wire D1Logic

variable {Q M : ℕ} {st : Ledger.State (Fin (M+1))} {req : Request (Fin (M+1))}
    {e : Variants.C1.Event (Fin (M+1))}

def sending : Variants.C1.Event (Fin (M+1)) → Request (Fin (M+1))
  | .join u | .update u => .update u
  | .grant u x => .add u x
  | .remove u x => .remove u x

theorem sending_eq (pub : Ledger.plan st req = .publish e) : sending e = req := by
  obtain ⟨_,_,h⟩ := Ledger.publish_origin pub
  cases req with
  | update x | add x _ | remove x _ =>
    unfold Roster.Permit Policy.publish at h
    split_ifs at h <;> cases h <;> rfl
  | _ => cases h

theorem initial_author (pub : Ledger.plan st req = .publish e)
    (empty : st.hist.seen = ∅) : st.owner = some e.author := by
  obtain ⟨u,own,h⟩ := Ledger.publish_origin pub
  have offline (a x : Fin (M+1)) :
      Policy.active st.hist.dag st.hist.event (st.hist.inbox a) x = false := by
    apply Policy.inactive_iff.mpr
    intro act
    obtain ⟨j,mem⟩ := active_rows act
    exact Finset.notMem_empty j (empty ▸ st.hist.sub a (Finset.mem_filter.mp mem).1)
  have pending (x : Fin (M+1)) :
      Policy.pending st.hist.dag st.hist.event (st.hist.inbox x) x = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨j,auth⟩ := Policy.pending_iff.mp yes
    exact Finset.notMem_empty j (empty ▸ st.hist.sub x auth.known)
  rw [own]
  cases req with
  | update x =>
    simp only [Roster.Permit,Policy.publish,offline,pending,Bool.false_eq_true,ite_false,
      Bool.or_false,decide_eq_true_eq,empty,true_and] at h
    split at h
    · rename_i eq
      cases h
      rw [eq]
      rfl
    contradiction
  | add a x | remove a x =>
    simp [Roster.Permit,Policy.publish,Policy.canGrant,Policy.canRemove,offline] at h
  | _ => cases h

def visibleBook (Q : ℕ) (st : Ledger.State (Fin (M+1))) :=
  code Q (if st.hist.seen = ∅ then none else st.owner) st.hist

def prepare (w req : Word) := if online w then w else setCreator w (uid req)

def item (req : Request (Fin (M+1))) (d : Ledger.Decision (Fin (M+1))) : Word :=
  match d with
  | .publish _ | .receive .. => requestCode req
  | _ => []

theorem ready_before (Q : ℕ) (pub : Ledger.plan st req = .publish e) :
    prepare (visibleBook Q st) (requestCode req) = Core.recorded Q st := by
  obtain ⟨u,own,_⟩ := Ledger.publish_origin pub
  by_cases empty : st.hist.seen = ∅
  · have id : uid (requestCode req) = e.author.val := by
      rw [←sending_eq pub]
      cases e <;> simp [sending,uid,requestCode,left_pair,right_pair,Event.author]
    rw [prepare,visibleBook,ite_eq_left empty,online_code,id,Core.recorded,
      initial_author pub empty]
    exact setCreator_value Q none st.hist _
  rw [prepare,visibleBook,ite_eq_right empty,online_code,Core.recorded,own]
  rfl

theorem ready_known (Q : ℕ) {d : Fin (M+1)} {j : ℕ}
    (got : Ledger.plan st req = .receive d j) :
    visibleBook Q st = Core.recorded Q st ∧
      prepare (visibleBook Q st) (requestCode req) = Core.recorded Q st := by
  obtain ⟨u,c,_,found⟩ := (Ledger.receive_origin got).1
  obtain ⟨v,own,_⟩ := Option.bind_eq_some_iff.mp found
  have seen := (Ledger.receive_origin got).2.2.1
  have old : st.hist.seen ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr ⟨j,seen⟩
  rw [visibleBook,ite_eq_right old,prepare,online_code,Core.recorded,own]
  exact ⟨rfl,rfl⟩

def refresh (M Q : ℕ) (w req : Word) :=
  (if req = [] then w else bookStep M Q (prepare w req) req).take (stateBound M Q)

theorem refresh_eq (h : Ledger.Valid st) (lt : st.hist.rank < Q+2)
    (req : Request (Fin (M+1))) :
    refresh M Q (visibleBook Q st) (item req (Ledger.plan st req)) =
      visibleBook Q (Ledger.step st req) := by
  have bound := (Ledger.rank_le st req).trans (Nat.succ_le_of_lt lt)
  have trim : (visibleBook Q (Ledger.step st req)).length ≤ stateBound M Q :=
    (core_length _ bound).trans (by unfold stateBound pairBudget; omega)
  have ne : requestCode req ≠ [] := by
    intro eq
    have len := congrArg List.length eq
    cases req <;> simp only [requestCode,size_pair,List.length_nil] at len <;> omega
  have done (before : prepare (visibleBook Q st) (requestCode req) = Core.recorded Q st)
      (after : (Ledger.step st req).hist.seen ≠ ∅) :
      refresh M Q (visibleBook Q st) (requestCode req) =
        visibleBook Q (Ledger.step st req) := by
    rw [refresh,ite_eq_right ne,before,update lt]
    rw [visibleBook,ite_eq_right after] at trim ⊢
    exact List.take_of_length_le trim
  cases hit : Ledger.plan st req with
  | publish e =>
    apply done (ready_before Q hit)
    rw [Ledger.history_publish hit]
    exact Finset.ne_empty_iff_nonempty.mpr (Finset.insert_nonempty ..)
  | receive d j =>
    apply done (ready_known Q hit).2
    exact Finset.ne_empty_iff_nonempty.mpr
      ⟨j,(Ledger.step_extends st req).seen (Ledger.receive_origin hit).2.2.1⟩
  | create u =>
    have empty := h.empty (Ledger.create_origin hit).2
    have eq : visibleBook Q (Ledger.step st req) = visibleBook Q st := by
      rw [visibleBook,visibleBook,Ledger.step,hit]
      simp only [Ledger.commit,Ledger.nextHist,empty,ite_true]
    rw [eq] at trim ⊢
    exact List.take_of_length_le trim
  | _ =>
    rw [Ledger.step,hit] at trim ⊢
    exact List.take_of_length_le trim

end Routing
end BeeKEMVariants.Dynamic.D1Transit
