module

public import Proofs.BeeKEM.Security.SelectLevelsDensityScale

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Admission

open Replay.Mixed (Seed)
open Neighborhood (Coord)

variable {R : Nat → Nat} {d : Target.Selectors m q} {p : PublicEvent m} {C : References m q}

theorem Listed.batched (ok : Listed R d p) : Batched R d p := by
  obtain ⟨C,all⟩ := ok
  exact ⟨_,C.poly.add (PolyBound.const 1),fun z ↦ Nat.succ_pos _,
    fun z k pos le ↦ (all z k pos le).pack (Nat.succ_pos _) (Nat.le_succ _)⟩

theorem Listed.distributed (ok : Listed R d p) : Distributed R d p := by
  obtain ⟨C,all⟩ := ok
  exact ⟨_,C.poly.add (PolyBound.const 1),fun z ↦ Nat.succ_pos _,
    fun z k pos le ↦ (all z k pos le).rich⟩

theorem all_iff : All C R d p ↔
    BetweenEvents q (overdue d) (C.pending (.full R) d) (exceptFor p) := by
  constructor
  · intro all z k pos le t run
    have eq := denied_overdue d z k pos t run.log
    constructor
    · intro late
      have no := eq.mpr late
      exact ⟨no.1,fun near ↦ no.2 ((run.checked no.1).mp near.full),
        Participation.denied_not_free no⟩
    intro lost
    exact or_iff_not_imp_left.mpr fun early ok ↦ early (eq.mp ⟨lost.1,
      fun yes ↦ lost.2.1 (all z k pos le t ⟨ok,run,lost.1,lost.2.2,yes⟩)⟩)
  intro between z k pos le t need
  obtain ⟨ok,run,hit,bad,check⟩ := need
  by_contra miss
  have late := ((between z k pos le t run).2 ⟨hit,miss,bad⟩).resolve_right
    (show ¬ exceptFor p z k t from fun no ↦ no ok)
  exact ((denied_overdue d z k pos t run.log).mpr late).2 check

variable (pm : PolyBound m) (pq : PolyBound q)
include pm pq

theorem batched_iff : Batched R d p ↔ Listed R d p := by
  refine ⟨?_,Listed.batched⟩
  rintro ⟨_,poly,pos,all⟩
  exact listed_of_width (width_poly pm pq (poly_height pq) poly)
    fun z k hk le ↦ Density.of_pack (pos z) (all z k hk le)

theorem distributed_iff : Distributed R d p ↔ Listed R d p := by
  refine ⟨?_,Listed.distributed⟩
  rintro ⟨_,poly,pos,all⟩
  exact listed_of_width (poly.mul (length_poly pm pq (poly_height pq)))
    fun z k hk le ↦ Density.of_rich (pos z) (all z k hk le)

theorem alternatives : Batched R d p ↔ Distributed R d p :=
  (batched_iff pm pq).trans (distributed_iff pm pq).symm

theorem between_iff : Batched R d p ↔ ∃ C : References m q,
    BetweenEvents q (overdue d) (C.pending (.full R) d) (exceptFor p) := by
  rw [batched_iff pm pq,Listed]
  exact exists_congr fun _ ↦ all_iff

end Admission

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
