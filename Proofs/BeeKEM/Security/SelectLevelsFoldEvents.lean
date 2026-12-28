module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

structure Same (a b : Transcript U) : Prop where
  dag : a.dag = b.dag
  log : Roster.events a.log = Roster.events b.log

variable {a b c : Transcript U}

theorem Same.refl (a : Transcript U) : Same a a := ⟨rfl,rfl⟩

theorem Same.trans (x : Same a b) (y : Same b c) : Same a c :=
  ⟨x.dag.trans y.dag,x.log.trans y.log⟩

theorem Same.record {S V : Type} {f g : Request U} {o l : Answer S V}
    (x : Same a b) (eq : Roster.item (f.record o) = Roster.item (g.record l)) :
    Same (a.record f o) (b.record g l) := by
  refine ⟨x.dag,?_⟩
  have prev := x.log
  unfold Roster.events at prev
  simp only [Transcript.record,Roster.events,List.filterMap_cons,eq,prev]

theorem Same.omit {S V : Type} {f : Request U} {o : Answer S V}
    (x : Same a b) (off : Roster.item (f.record o) = none) :
    Same (a.record f o) b := by
  refine ⟨x.dag,?_⟩
  simp only [Transcript.record,Roster.events,List.filterMap_cons,off]
  exact x.log

theorem Same.update (x : Same t r) (b : User m) (e : Nat) :
    Query.update b e ∈ t.log ↔ Query.update b e ∈ r.log := by
  rw [← Roster.update_log,← Roster.update_log,x.log]

theorem Same.issued (x : Same t r) (i : Slot q) : Evidence.issued t i = Evidence.issued r i := by
  rw [Bool.eq_iff_iff,Evidence.issued_iff,Evidence.issued_iff]
  exact exists_congr fun b ↦ x.update b _

theorem Same.replay {L : Type} [DecidableEq L] (x : Same t r)
    (z : HeaderLog.Tags L m q h) (n : Nat) :
    HeaderLog.replay z t.dag t.log n = HeaderLog.replay z r.dag r.log n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [x.dag] at ih ⊢
    simp only [HeaderLog.replay,ih,HeaderLog.network,HeaderLog.founder,HeaderLog.action,
      Roster.creator,Roster.eventAt,x.log]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
