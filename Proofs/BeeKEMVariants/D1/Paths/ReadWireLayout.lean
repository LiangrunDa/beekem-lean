module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWire

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire

variable {α β γ A : Type} {Q M n i j k l : ℕ} {x : Fin M} {q : Fin Q}
  {e f : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}
  {order : Fin Q → List ℕ}

theorem roster_names (ok : Origin tr n i q) :
    let a := (tr.base n).state.hist.event i
    (Meta.historyList tr q a).map (Head.LocalName.address (Meta.afterState tr q)) =
      (Meta.historyList tr q a).map (labelAt tr n) := by
  intro a
  apply List.map_congr_left
  intro j mem
  have inside := List.mem_toFinset.mpr mem
  rw [Meta.historyList,(listAt_spec _).2] at inside
  have present : j ∈ (Meta.afterState tr q).hist.seen := by
    rw [Meta.history_eq tr ok.pub]
    exact ((tr.idx q).state.hist.publish a).dag.event_subset
      ((tr.idx q).state.hist.publish a).closed (Finset.mem_insert_self ..)
      (roster_sub _ _ inside)
  exact (Head.LocalName.address_stable (tr.sound _ q.isLt).valid
    (tr.later (n := q.val+1) ok.earlier ok.le) present).symm

theorem layout_eq (ok : Origin tr n i q) :
    let a := (tr.base n).state.hist.event i
    layout (Meta.causal tr q a).refs (Meta.actionData tr q a) =
      some (namedOp tr n q a) := by
  intro a
  rw [Meta.actionData,namedOp]
  dsimp only
  cases src : (Address.args tr q a).source with
  | some j =>
    obtain ⟨refs,old⟩ := origin_ref ok src
    rw [refs,old]
    rfl
  | none =>
    have good : (Address.args tr q a).good (tr.idx q).state.hist a
        (D1Reset.OnTrace.cached tr q) := D1Reset.reference_good ..
    rw [D1Reset.Input.good,src] at good
    obtain ⟨off,eq,_⟩ := good
    have miss : Meta.source tr q a = none := (D1Reset.no_source _ _ _).mpr off
    rw [miss]
    dsimp only [layout]
    rw [roster_names ok,eq]
    rfl

theorem extract_record (ok : Origin tr n i q) (length : ℕ) {α' γ' : Type}
    (xs : Patch α' γ') :
    let a := (tr.base n).state.hist.event i
    extract (Meta.record tr q a length) xs =
      some ⟨labelAt tr n i,a,xs,namedOp tr n q a⟩ := by
  intro a
  have event := Meta.real_event tr ok.pub length
  dsimp only [Meta.record,Meta.mainData,Meta.eventOf] at event
  dsimp only [extract,Meta.record,Meta.mainData]
  rw [layout_eq ok,Option.map_some]
  rw [Option.some.inj event,origin_name ok]

end BeeKEMVariants.Dynamic.D1ReadWire
