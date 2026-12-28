module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossSource

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross

open IdealSecret SingleChallenge Wide Wide.Select
open Wide.Select.Timing

open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune.Filtered
open Common.Pack

namespace Projection

variable {m q k d W n L : Nat} {i j : Wide.Slot q} {x : User m}
  {t v : Trace m} {xs : Set (Trace m)} {use : Common.Access m}
  {label : Trace m → Fin L} {B : Nat}

open Phase.Traffic

namespace Causal

variable {a b : User m} {l : Wide.Slot q} {e : Nat} {P : Suite} {Ω : Type}
    {s : BeeKEM.Sample (User m) P}

open Roster

theorem update_iff {qs : List (Query (User m))} (order : Serial 1 qs) (pos : 0 < e) :
    Query.update b e ∈ qs ↔ eventAt qs e = some (.update b) := by
  unfold eventAt
  cases found : (events qs).find? (fun x ↦ decide (x.1 = e)) with
  | none =>
    refine ⟨fun up ↦ ?_,fun h ↦ by contradiction⟩
    exact (List.find?_eq_none.mp found _ (update_log.mpr up) (by simp)).elim
  | some p =>
    rcases p with ⟨l,x⟩
    have marked := List.find?_some found
    have eq : l = e := of_decide_eq_true marked
    subst l
    have mem := List.mem_of_find?_eq_some found
    rw [Option.map_some,Option.some.injEq]
    constructor
    · intro up
      obtain ⟨r,inLog,matchR⟩ := List.mem_filterMap.mp mem
      have num : Common.Pack.issued r = e := by
        cases r <;> simp [item,Common.Pack.issued] at matchR ⊢ <;> exact matchR.1
      obtain rfl := order.unique up inLog pos num.symm
      exact (Prod.mk.inj (Option.some.inj matchR)).2.symm
    intro h
    change x = .update b at h
    subst x
    exact update_log.mp mem

structure Past (t v : Trace m) (i : Wide.Slot q) : Prop where
  graph : ∀ e ∈ t.dag.atEvent (i.val+1), t.dag.past e = v.dag.past e
  event : ∀ e ∈ t.dag.atEvent (i.val+1), eventAt t.log e = eventAt v.log e

theorem Past.view (same : Past t v i) :
    t.dag.atEvent (i.val+1) = v.dag.atEvent (i.val+1) := by
  rw [DAG.atEvent,DAG.atEvent,same.graph _ (Finset.mem_insert_self ..)]

theorem Past.symm (same : Past t v i) : Past v t i :=
  ⟨fun _ h ↦ (same.graph _ (same.view.symm ▸ h)).symm,
   fun _ h ↦ (same.event _ (same.view.symm ▸ h)).symm⟩

theorem Past.below (same : Past t v i) (mem : j.val+1 ∈ t.dag.atEvent (i.val+1)) :
    Past t v j :=
  let sub := t.dag.event_subset (t.dag.event_closed _) mem
  ⟨fun _ h ↦ same.graph _ (sub h),fun _ h ↦ same.event _ (sub h)⟩

theorem Past.stamp (same : Past t v i) :
    Roster.stamp t.dag t.log (i.val+1) = Roster.stamp v.dag v.log (i.val+1) := by
  have root : creator t.dag t.log (i.val+1) = creator v.dag v.log (i.val+1) := by
    have start : first t.dag (i.val+1) = first v.dag (i.val+1) :=
      le_antisymm (Finset.min'_le _ _ (same.view.symm ▸ first_mem v.dag _))
        (Finset.min'_le _ _ (same.view ▸ first_mem t.dag _))
    rw [creator,creator,same.event _ (first_mem ..),start]
  have stable := Phase.Renew.BranchRule.replay_eq (s := t.dag.past (i.val+1)) root
    (fun _ old ↦ same.graph _ (Finset.mem_insert_of_mem old))
    (fun _ old ↦ same.event _ (Finset.mem_insert_of_mem old))
  rw [Roster.stamp,Roster.stamp,stable,same.graph _ (Finset.mem_insert_self ..)]

theorem Past.current (same : Past t v i) (l : Ground t) (up : IsUpdate t.log (i.val+1))
    (x : User m) : source t.dag t.log (i.val+1) x = source v.dag v.log (i.val+1) x := by
  rw [Roster.source,Roster.source,← same.stamp]
  cases label : Roster.stamp t.dag t.log (i.val+1) x with
  | none => rfl
  | some z =>
    cases z with
    | zero => rfl
    | succ o =>
      have old := l.prior _ (Nat.succ_pos _) up _ _ label
      simp only [Option.map_some,Roster.entry,same.event _ (Finset.mem_insert_of_mem old)]

theorem Past.needs (same : Past t v i) (l : Ground t) (r : Ground v)
    {src : Option Nat} (need : Needs t i x src) : Needs v i x src := by
  obtain ⟨u,up,ne,sent⟩ := need
  refine ⟨u,?_,ne,(same.current l ⟨u,up⟩ _).symm.trans sent⟩
  rw [update_iff r.serial (Nat.succ_pos _),← same.event _ (Finset.mem_insert_self ..)]
  exact (update_iff l.serial (Nat.succ_pos _)).mp up

theorem Past.preserves (same : Past t v i) (l : Ground t) (r : Ground v) : Preserves t v i := by
  intro j dep
  have prev := same.below (j := j) dep.in_view
  exact ⟨fun _ need ↦ prev.needs l r need,fun _ ⟨x,need⟩ ↦ ⟨x,prev.needs l r need⟩⟩

end Causal
end Projection
end Observe.Windows.Cross

end Proofs.BeeKEM.Security.Live.Agreement
