module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackFields

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

namespace Serial
noncomputable section
open Stage D1Wire
variable {α β γ : Type} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    (tr : Trace Q M α β γ A)

def before (q : Fin Q) := Core.recorded Q (tr.idx q).state
def after (q : Fin Q) := Core.recorded Q (tr.base (q.val+1)).state
def books (q : Fin Q) := Flat.book Q (tr.idx q).book

theorem history_eq (pub : tr.Posted q a) :
    history M Q (before tr q) (after tr q) = Meta.historyList tr q a := by
  have lt := Flat.room (tr.certified q)
  have h := Meta.history_eq tr pub
  rw [Meta.afterState] at h
  simp only [history,before,after,Core.recorded,D1Logic.rank_code,h,
    D1Logic.slice_code _ _ lt,Flat.listAt_value _ _ (D1Logic.Small.slice _ lt)]
  rfl

theorem slot_eq (pub : tr.Posted q a) {i : ℕ} (mem : i ∈ Meta.historyList tr q a) :
    address (Counts.address (after tr q) i) =
      (Meta.address tr.anchor).put (Head.LocalName.address (Meta.afterState tr q) i) := by
  have known := (Ledger.index_sound (Meta.slot_address tr pub mem)).1
  have hi := D1Logic.Small.view (Flat.room (tr.sound (q.val+1) q.isLt)).le _ known
  rw [after,Counts.address_value _ hi,address_eq tr.anchor]
  rfl

theorem layout_eq (pub : tr.Posted q a) :
    layout M Q (books tr q) (before tr q) (after tr q) (D1Logic.ev a) =
      (Meta.edits tr.anchor).put (Meta.actionData tr q a) := by
  have lt := Flat.room (tr.certified q)
  have src : Flat.sourceVersion Q (books tr q) (before tr q) a.author.val =
      maybeCode Flat.encode (Meta.source tr q a) :=
    Flat.sourceVersion_value _ _ _ lt.le
  rw [layout,D1Logic.uid_ev,src,Meta.actionData]
  cases source : Meta.source tr q a with
  | none =>
    have rows : (Meta.historyList tr q a).flatMap (fun i ↦ address (Counts.address (after tr q) i))
        = ((Meta.historyList tr q a).map (Head.LocalName.address (Meta.afterState tr q))).flatMap
          (Meta.address tr.anchor).put := by
      rw [List.flatMap_map]
      rw [List.flatMap_def,List.flatMap_def]
      exact congrArg List.flatten (List.map_congr_left fun _ h ↦ slot_eq tr pub h)
    simp only [maybeCode,absent,hasEvent,left_pair,history_eq tr pub]
    change (1 :: _ :: _) = 1 :: ((List.map _ _).length :: _)
    rw [List.length_map,rows]
    rfl
  | some v =>
    have ok := (tr.certified q).cat.get (x := a.author) (v := v) source
    simp only [maybeCode,present,hasEvent,left_pair,right_pair,before,Core.recorded,
      Flat.act_value _ _ lt.le ok,change_eq]
    rfl

theorem body_eq (pub : tr.Posted q a) (bytes : ℕ) :
    details M Q q.val (books tr q) (before tr q) (after tr q) (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q))) bytes =
      (Meta.details tr.anchor).put (Meta.mainData tr q a bytes) := by
  have plan := Stage.Index.event_iff.mp pub
  have event : right (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q))) = D1Logic.ev a := by
    rw [plan,← D1Logic.decision_eq,D1Logic.decision,D1Logic.post,right_pair]
  have frame : Flat.work M Q q.val (books tr q) (before tr q) (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q))) =
      Flat.encode (tr.frame q) := Flat.frame_value tr q _
  have lt := (Flat.room (tr.certified q)).le
  have bound := D1Logic.Small.box a.author lt
  have op : op Q (before tr q) (D1Logic.ev a) =
      (Meta.operations tr.anchor).put (Meta.operation (tr.idx q).state.hist a) :=
    op_eq _ _ _ lt
  simp only [details,event,op,layout_eq tr pub,frame,Flat.count_encode]
  simp only [before,Core.recorded,
    D1Logic.uid_ev,D1Logic.box_code,D1Logic.structuralIds_value _ _ bound,Counts.size_value]
  rfl

end
end Serial

end BeeKEMVariants.Dynamic.Feedback
