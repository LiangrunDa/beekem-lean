module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackArchive
public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingPublic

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

def read {M : ℕ} (anchor : Fin (M+1)) (cell : Word) : Word :=
  let plan := left cell
  let body := right cell
  let stamped := left body
  if right body = [true] then
    pair (encUnary 7) (pair (left plan) (pair (right stamped) (right plan)))
  else
    match (Meta.checked anchor (left stamped)).bind (fun f ↦ Meta.eventOf f.info) with
    | some e => requestCode (sending e)
    | none => []

theorem read_empty {M : ℕ} (anchor : Fin (M+1)) :
    Meta.checked anchor [] = none := by
  cases h : Meta.checked anchor [] with
  | none => rfl
  | some v => exact (Archive.checked_empty anchor v h).elim

def cell (tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A))
    (i : Fin (q z+1)) (req : Request (Fin (m z+1))) :=
  pair (schedule true (requestCode req))
    (pair (sent tr i) [accepted ((tr.idx i).plan (tr.cmd i))])

theorem update_cell (cmd : tr.cmd i = .inr req) (S : Setup P bits) (W : Wire P) :
    history S W true tr (i.val+1) = pair (cell tr i req) (history S W true tr i.val) := by
  rw [history_next S W true tr cmd,log,packet,Send.raw,ack_response]
  rfl

theorem Correct.read_back (ok : Correct I g a x y v X tr p i) (fit : Send.fits S W p)
    (standard : tr.π = Embedding.primitive S z) (honest : tr.lane = Recover.lane S z X)
    (cmd : tr.cmd i = .inr req) :
    read tr.anchor (cell tr i req) = item req ((tr.idx i).plan (tr.cmd i)) := by
  by_cases got : ∃ d j, Send.received tr i d j
  · obtain ⟨d,j,h⟩ := got
    obtain ⟨u,c,rfl,_,_,_,eq,_⟩ := ok.arrived cmd h
    unfold Send.received at h
    simp only [read,cell,h,scheduled,accepted,left_pair,right_pair,ite_true,eq]
    rfl
  have no : ∀ d j, ¬Send.received tr i d j := fun d h ↦ not_exists.mp (not_exists.mp got d) h
  have miss : accepted ((tr.idx i).plan (tr.cmd i)) = false := by
    cases h : (tr.idx i).plan (tr.cmd i) with
    | receive d j => exact (no d j h).elim
    | _ => rfl
  simp only [read,cell,miss,left_pair,right_pair]
  rw [show left (sent tr i) = frame tr i from rfl]
  by_cases pub : ∃ e, tr.Posted i e
  · obtain ⟨e,pub⟩ := pub
    have issued := Stage.Index.event_iff.mp pub
    rw [ok.main e pub,Meta.checked_submit I tr standard honest pub (fit z),issued]
    dsimp only [Option.bind,Meta.message,Meta.info]
    rw [Meta.real_event tr pub]
    rw [cmd,Stage.Index.plan] at issued
    exact congrArg requestCode (sending_eq issued)
  rw [ok.silent (not_exists.mp pub) no,read_empty]
  cases h : (tr.idx i).plan (tr.cmd i) with
  | publish e => exact (pub ⟨e,Stage.Index.event_iff.mpr h⟩).elim
  | receive d j => exact (no d j h).elim
  | _ => rfl

def project (request cell : Word) : Word :=
  let body := right cell
  if right body = [true] then request
  else if left (left body) = [] then [] else request

@[fun_prop] theorem project_time {T : Type} {e : T ↪ Word} {req out : T → Word}
    (hr : ComputableInPolyTime req e encBits) (ho : ComputableInPolyTime out e encBits) :
    ComputableInPolyTime (fun x ↦ project (req x) (out x)) e encBits := by
  have body := right_time ho
  exact ((right_time body).decide_eq' (.const [true])).ite_decide hr
    (((left_time (left_time body)).decide_eq' (.const [])).ite_decide (.const []) hr)

theorem Correct.project_back (ok : Correct I g a x y v X tr p i) (fit : Send.fits S W p)
    (standard : tr.π = Embedding.primitive S z) (honest : tr.lane = Recover.lane S z X)
    (req : Request (Fin (m z+1))) :
    project (requestCode req) (cell tr i req) = item req ((tr.idx i).plan (tr.cmd i)) := by
  simp only [project,cell,left_pair,right_pair]
  rw [show left (sent tr i) = frame tr i from rfl]
  cases hit : (tr.idx i).plan (tr.cmd i) with
  | receive => rfl
  | publish e =>
    have pub := Stage.Index.event_iff.mpr hit
    have ne : frame tr i ≠ [] := by
      intro emp
      have eq := Meta.checked_submit I tr standard honest pub (fit z)
        (g.group z) (Send.mainTag g (p z) (List.ofFn x) W tr i e)
      rw [←ok.main e pub,emp,read_empty] at eq
      contradiction
    rw [ite_eq_right ne]
    rfl
  | _ =>
    have emp : frame tr i = [] := by
      apply ok.silent
      · intro e pub
        have eq := Stage.Index.event_iff.mp pub
        rw [hit] at eq
        contradiction
      · intro u j got
        rw [Send.received,hit] at got
        contradiction
    rw [emp]
    rfl

end Routing
end BeeKEMVariants.Dynamic.D1Transit
