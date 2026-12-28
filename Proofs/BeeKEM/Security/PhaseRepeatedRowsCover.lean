module

public import Proofs.BeeKEM.Security.PhaseRepeatedRowsHit
public import Proofs.BeeKEM.Security.GeneralRecoveryScan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

namespace Rows

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m d : Nat} {a b : User m} {xs : List (User m)}
    {i : Wide.Slot q} {s : View} {rs : List Nat}

variable {cut : Nat} {g : DAG} {rows : Wide.Slot q → Bool}
    {qs : List (Query (User m))} {t : Transcript (User m)}
    {use : Common.Access m}

def Marking (cut : Nat) (qs : List (Query (User m))) (rows : Wide.Slot q → Bool) :=
  ∀ i, rows i = true ↔ i.val+1 ≤ cut ∨ Checkpoint qs (i.val+1)

theorem Marking.replaced (marks : Marking cut qs rows) (solo : Branch.Solo cut qs a) :
    Relay.Replaced rows g qs := by
  intro i _ u sent b ne active j off old rot
  have early := solo.locality g i u sent b ne active _ old rot
  exact False.elim (Bool.false_ne_true (off.symm.trans ((marks j).mpr (.inl early))))

theorem Marking.reached (marks : Marking cut qs rows) (arrived : Branch.Arrived cut qs) :
    Relay.Reached rows qs := by
  intro x s leak
  obtain ⟨c,point,seen,cap,earlier⟩ := arrived x s leak
  let found := s ∩ Scan.points qs
  have base : c ∈ found := Finset.mem_inter.mpr ⟨seen,Scan.mem_points.mpr point⟩
  have nonempty : found.Nonempty := ⟨_,base⟩
  have mem := Finset.mem_inter.mp (found.max'_mem nonempty)
  have high := Finset.le_max' found c base
  refine ⟨_,Scan.mem_points.mp mem.2,mem.1,?_,?_⟩
  · exact fun j old u join ↦ (earlier j old u join).trans high
  · intro i mark yes _
    rcases (marks i).mp mark with early | hit
    · exact (early.trans cap).trans high
    exact Finset.le_max' found _ (Finset.mem_inter.mpr ⟨yes,Scan.mem_points.mpr hit⟩)

theorem Marking.valid (marks : Marking cut t.log rows)
    (solo : Branch.Solo cut t.log a) (arrived : Branch.Arrived cut t.log)
    (real : Actual t.dag t.log) (safe : BeePred t.dag k t.log) :
    Common.ValidMask use k t (Relay.mask m rows) :=
  ⟨fun i hit ↦ (marks i).mpr (.inr (Branch.checkpoint hit)),
    Relay.usable_of_suffix real safe (marks.replaced solo)
      ((marks.reached arrived).suffix real)⟩

theorem cover (good : (a :: b :: xs).Nodup) (mem : xs.length+5 ∈ s)
    (log : t.log = history a b xs s rs)
    (real : Actual t.dag t.log) (safe : BeePred t.dag k t.log) :
    Common.ValidMask use k t ((program m q (xs.length+5)).plan.selected 0 t) := by
  let values (i : Wide.Slot q) := choose (xs.length+5) i (beforeRow i t.log)
  have marks : Marking (xs.length+5) t.log values := by
    intro i
    unfold values
    rw [log]
    exact selected_iff good
  apply marks.valid (a := a) _ _ real safe
  · rw [log]
    exact history_solo good
  · rw [log]
    exact history_arrived good mem

theorem admitted (good : (a :: b :: xs).Nodup) (mem : xs.length+5 ∈ s)
    (log : t.log = history a b xs s rs)
    (real : Actual t.dag t.log) (safe : BeePred t.dag k t.log) :
    ((program m q (xs.length+5)).plan.earliest (by decide) k use).ok t = true :=
  (RowPlan.earliest_iff ..).mpr ⟨0,cover good mem log real safe⟩

end Rows
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
