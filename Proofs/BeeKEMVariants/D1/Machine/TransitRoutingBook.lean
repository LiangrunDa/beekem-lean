module

public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingAccess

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

variable {Q M : ℕ} {st : Ledger.State (Fin (M+1))}

def report (req : Request (Fin (M+1))) (d : Ledger.Decision (Fin (M+1))) : Word :=
  match d with
  | .create _ | .publish _ | .receive .. => requestCode req
  | _ => []

def bookStep (M Q : ℕ) (w req : Word) :=
  if req = [] then w else nextCore M Q w (plan Q (pair w (pair (viewCode ∅) [])) req)

theorem bookStep_time {X : Type} {e : X ↪ Word} {w req : X → Word} {M Q : X → ℕ}
    (hm : ComputableInPolyTime M e encUnary) (hq : ComputableInPolyTime Q e encUnary)
    (hw : ComputableInPolyTime w e encBits) (hr : ComputableInPolyTime req e encBits) :
    ComputableInPolyTime (fun x ↦ bookStep (M x) (Q x) (w x) (req x)) e encBits := by
  have d := plan_time hq (pair_time hw (.const (pair (viewCode ∅) []))) hr
  exact (hr.decide_eq' (.const [])).ite_decide hw (nextCore_time hm hq hw d)

def erased (st : Ledger.State (Fin (M+1))) := { st with used := ∅, log := [] }

theorem same (req : Request (Fin (M+1))) :
    (Ledger.step (erased st) req).owner = (Ledger.step st req).owner ∧
    (Ledger.step (erased st) req).hist = (Ledger.step st req).hist := by
  cases req with
  | challenge u c | reveal u c =>
    simp only [Ledger.step,Ledger.commit,Ledger.plan]
    cases Ledger.fetch (erased st) u c <;> cases Ledger.fetch st u c <;> exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

theorem update (bound : st.hist.rank < Q+2) (req : Request (Fin (M+1))) :
    bookStep M Q (Core.recorded Q st) (requestCode req) = Core.recorded Q (Ledger.step st req) := by
  have ne : requestCode req ≠ [] := by
    intro eq
    have len := congrArg List.length eq
    cases req <;> simp only [requestCode,size_pair,List.length_nil] at len <;> omega
  rw [bookStep,ite_eq_right ne]
  change nextCore M Q (code Q (erased st).owner (erased st).hist)
    (plan Q (encode Q (erased st)) (requestCode req)) = _
  rw [plan_value (s:=erased st) bound.le _,nextCore_value (s:=erased st) _ bound]
  rw [(same req).1,(same req).2]
  rfl

theorem update_report (bound : st.hist.rank < Q+2) (req : Request (Fin (M+1))) :
    bookStep M Q (Core.recorded Q st) (report req (Ledger.plan st req)) =
      Core.recorded Q (Ledger.step st req) := by
  have old := update bound req
  cases hit : Ledger.plan st req with
  | create _ | publish _ | receive _ _ => exact old
  | _ => rw [Ledger.step,hit]; rfl

variable {α β γ A : Type} (tr : Trace Q (M+1) α β γ A)

def reports : ℕ → List Word
  | 0 => []
  | n+1 =>
    if h : n < Q then
      let i : Fin Q := ⟨n,h⟩
      match tr.cmd i with
      | .inr req => reports n ++ [report req ((tr.idx i).plan (.inr req))]
      | .inl _ => reports n
    else reports n

def clipped (M Q : ℕ) (w req : Word) := (bookStep M Q w req).take (stateBound M Q)

def book (M Q anchor : ℕ) (rs : List Word) :=
  rs.foldl (clipped M Q) (left (D1Logic.start M Q anchor))

theorem replay_book {n : ℕ} (le : n ≤ Q) :
    book M Q tr.anchor.val (reports tr n) = Core.recorded Q (tr.base n).state := by
  induction n with
  | zero =>
    rw [book,reports,List.foldl_nil,start_value,core_encode,Trace.base,tr.start]
    rfl
  | succ n ih =>
    let i : Fin Q := ⟨n,le⟩
    have prior := ih (Nat.le_of_succ_le le)
    have old : tr.idx i = tr.base n := tr.old i
    have later : tr.base (n+1) = tr.after i := tr.ending i
    rw [←old] at prior
    rw [reports,dite_eq_left (show n < Q from le),later,Trace.after]
    cases cmd : tr.cmd i with
    | inl b =>
      simp only [show tr.cmd ⟨n,le⟩ = _ from cmd]
      exact prior
    | inr req =>
      simp only [show tr.cmd ⟨n,le⟩ = _ from cmd,book,List.foldl_append,List.foldl_cons,
        List.foldl_nil]
      unfold book at prior
      rw [prior,clipped,Stage.Index.plan,update_report (sized_idx tr i).2]
      apply List.take_of_length_le
      have sz := core_length ((Ledger.step (tr.idx i).state req).owner)
        (show (Ledger.step (tr.idx i).state req).hist.rank ≤ Q+2 by
          have l := Ledger.rank_le (tr.idx i).state req
          have k := (sized_idx tr i).2
          omega)
      exact sz.trans (by unfold stateBound pairBudget; omega)

section Time
variable {T : Type} {e : T ↪ Word} {M Q anchor : T → ℕ} {rs : T → List Word} {req : T → Word}

@[fun_prop] theorem book_time
    (hm : ComputableInPolyTime M e encUnary) (hq : ComputableInPolyTime Q e encUnary)
    (ha : ComputableInPolyTime anchor e encUnary)
    (hr : ComputableInPolyTime rs e (encList encBits)) :
    ComputableInPolyTime (fun z ↦ book (M z) (Q z) (anchor z) (rs z)) e encBits := by
  have old := ComputableInPolyTime.fst (encProd e encBits) encBits
  have req := ComputableInPolyTime.snd (encProd e encBits) encBits
  have move := bookStep_time (hm.comp old.fst') (hq.comp old.fst') old.snd' req
  have next := take_time move ((stateBound_time hm hq).comp old.fst')
  exact foldlWith_of_bounded_growth (step := fun z ↦ clipped (M z) (Q z))
    id' hr (left_time (D1Logic.start_time hm hq ha)) next (stateBound_time hm hq).polyBounded
    fun _ _ _ _ ↦ (List.length_take_le _ _).trans (Nat.le_add_left _ _)

@[fun_prop] theorem missing_time
    (hm : ComputableInPolyTime M e encUnary) (hq : ComputableInPolyTime Q e encUnary)
    (ha : ComputableInPolyTime anchor e encUnary)
    (hr : ComputableInPolyTime rs e (encList encBits))
    (h : ComputableInPolyTime req e encBits) :
    ComputableInPolyTime
      (fun z ↦ need (Q z) (book (M z) (Q z) (anchor z) (rs z)) (req z)) e (encList encBits) :=
  need_time hq (book_time hm hq ha hr) h

end Time

theorem logical {i : Fin Q} {j : ℕ} {d : Fin (M+1)} {req : Request (Fin (M+1))}
    (cmd : tr.cmd i = .inr req) (got : Send.received tr i d j) :
    need Q (book M Q tr.anchor.val (reports tr i.val)) (requestCode req) =
      ((tr.base (i.val+1)).state.hist.inbox d \ (tr.idx i).state.hist.inbox d).sort.map
        (fun k ↦ Counts.name (Head.LocalName.address (tr.idx i).state k)) := by
  rw [replay_book tr i.isLt.le,←tr.old i,delivery_inbox cmd got]
  exact need_success cmd got

end Routing
end BeeKEMVariants.Dynamic.D1Transit
