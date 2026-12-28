module

public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingIndex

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

variable {M Q : ℕ}

variable {α β γ A : Type} (tr : Trace Q (M+1) α β γ A)

def records : ℕ → List Word
  | 0 => []
  | n+1 =>
    if h : n < Q then
      let i : Fin Q := ⟨n,h⟩
      match tr.cmd i with
      | .inr req => records n ++ [item req ((tr.idx i).plan (.inr req))]
      | .inl _ => records n
    else records n

def rebuild (M Q anchor : ℕ) (rs : List Word) :=
  rs.foldl (refresh M Q) (left (D1Logic.start M Q anchor))

theorem replay_public {n : ℕ} (le : n ≤ Q) :
    rebuild M Q tr.anchor.val (records tr n) = visibleBook Q (tr.base n).state := by
  induction n with
  | zero =>
    rw [rebuild,records,List.foldl_nil,start_value,core_encode,Trace.base,tr.start]
    rfl
  | succ n ih =>
    let i : Fin Q := ⟨n,le⟩
    have prior := ih (Nat.le_of_succ_le le)
    have old : tr.idx i = tr.base n := tr.old i
    have later : tr.base (n+1) = tr.after i := tr.ending i
    rw [←old] at prior
    rw [records,dite_eq_left (show n < Q from le),later,Trace.after]
    cases cmd : tr.cmd i with
    | inl b =>
      simp only [show tr.cmd ⟨n,le⟩ = _ from cmd]
      exact prior
    | inr req =>
      simp only [show tr.cmd ⟨n,le⟩ = _ from cmd,rebuild,List.foldl_append,List.foldl_cons,
        List.foldl_nil]
      unfold rebuild at prior
      rw [prior,Stage.Index.plan]
      exact refresh_eq (tr.certified i).valid (sized_idx tr i).2 req

@[fun_prop] theorem prepare_time {T : Type} {e : T ↪ Word} {w req : T → Word}
    (hw : ComputableInPolyTime w e encBits) (hr : ComputableInPolyTime req e encBits) :
    ComputableInPolyTime (fun z ↦ prepare (w z) (req z)) e encBits :=
  (online_time hw).ite hw (setCreator_time hw (uid_time hr))

section Time
variable {T : Type} {e : T ↪ Word} {M Q anchor : T → ℕ} {rs : T → List Word} {req : T → Word}

@[fun_prop] theorem rebuild_time
    (hm : ComputableInPolyTime M e encUnary) (hq : ComputableInPolyTime Q e encUnary)
    (ha : ComputableInPolyTime anchor e encUnary)
    (hr : ComputableInPolyTime rs e (encList encBits)) :
    ComputableInPolyTime (fun z ↦ rebuild (M z) (Q z) (anchor z) (rs z)) e encBits := by
  have old := ComputableInPolyTime.fst (encProd e encBits) encBits
  have req := ComputableInPolyTime.snd (encProd e encBits) encBits
  have move := prepare_time old.snd' req
  have inner := bookStep_time (hm.comp old.fst') (hq.comp old.fst') move req
  have body := (req.decide_eq' (.const [])).ite_decide old.snd' inner
  have next := take_time body ((stateBound_time hm hq).comp old.fst')
  exact foldlWith_of_bounded_growth (step := fun z ↦ refresh (M z) (Q z))
    id' hr (left_time (D1Logic.start_time hm hq ha)) next (stateBound_time hm hq).polyBounded
    fun _ _ _ _ ↦ (List.length_take_le _ _).trans (Nat.le_add_left _ _)

@[fun_prop] theorem access_time
    (hm : ComputableInPolyTime M e encUnary) (hq : ComputableInPolyTime Q e encUnary)
    (ha : ComputableInPolyTime anchor e encUnary)
    (hr : ComputableInPolyTime rs e (encList encBits))
    (h : ComputableInPolyTime req e encBits) :
    ComputableInPolyTime
      (fun z ↦ need (Q z) (rebuild (M z) (Q z) (anchor z) (rs z)) (req z)) e (encList encBits) :=
  need_time hq (rebuild_time hm hq ha hr) h

end Time

variable {req : Request (Fin (M+1))} {d : Fin (M+1)} {j : ℕ} {i : Fin Q}

theorem accessed (cmd : tr.cmd i = .inr req) (got : Send.received tr i d j) :
    need Q (rebuild M Q tr.anchor.val (records tr i.val))
      (item req ((tr.idx i).plan (tr.cmd i))) =
      ((tr.base (i.val+1)).state.hist.inbox d \ (tr.idx i).state.hist.inbox d).sort.map
        (fun k ↦ Counts.name (Head.LocalName.address (tr.idx i).state k)) := by
  have received := got
  rw [Send.received,cmd,Stage.Index.plan] at received
  rw [replay_public tr i.isLt.le,←tr.old i,(ready_known Q received).1,delivery_inbox cmd got]
  unfold Send.received at got
  rw [got]
  exact need_success cmd got

theorem skipped (cmd : tr.cmd i = .inr req) (no : ∀ d j, ¬Send.received tr i d j) :
    need Q (rebuild M Q tr.anchor.val (records tr i.val))
      (item req ((tr.idx i).plan (tr.cmd i))) = [] := by
  cases hit : (tr.idx i).plan (tr.cmd i) with
  | receive d j => exact (no d j hit).elim
  | publish e =>
    rw [cmd,Stage.Index.plan] at hit
    rw [← sending_eq hit]
    cases e <;> rfl
  | _ => rfl

end Routing
end BeeKEMVariants.Dynamic.D1Transit
