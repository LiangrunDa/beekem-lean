module

public import Proofs.BeeKEM.Security.PhaseTrafficScanAuditPrefix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows.Audit

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Online Serial throughRow)
open Pack.Labeling (Palette)
open Learning.BatchFit.Prune
open Learning.Joint.Meter.Color
open Pack.Meter (Routine)
open Cost (Tick ViewBound)
open Learning (Replayed)
open Agreement (StableLog)

open Agreement.Observe (Probe)
open Agreement.Observe (protect protectCharge protect_within protect_poly)
open List

variable {m q L W : Nat → Nat} (T : Family m q L W) (z : Nat)

def Fits (d : Nat) (t : Transcript (User (m z))) : Prop :=
  ∃ i, Between (T.field z d) d (T.rows z d) i t

def once (d : Nat) : Probe (User (m z)) := fun g xs ↦
  let valid := Cost.check g d xs
  let v := T.routine z d
  let a := T.read z d
  let ok := inspect (T.positive z) v.value a.value d ⟨g,xs,false,false⟩
  ⟨!valid.value || ok.value,valid.steps + v.steps + a.steps + ok.steps + 8⟩

theorem once_iff (d : Nat) (t : Transcript (User (m z))) :
    (once T z d t.dag t.log).value = true ↔ (BeePred t.dag d t.log → Fits T z d t) := by
  have same : Fits T z d ⟨t.dag,t.log,false,false⟩ ↔ Fits T z d t :=
    exists_congr fun _ ↦ ⟨fun h ↦ ⟨h.initial,h.row,h.wallet⟩,fun h ↦ ⟨h.initial,h.row,h.wallet⟩⟩
  rw [← same,← Cost.check_iff]
  simp only [once,Bool.or_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,inspect_iff,Fits]
  cases (Cost.check t.dag d t.log).value <;> simp

def probe : Probe (User (m z)) := fun g xs ↦
  let all := Cost.every (range (q z+2)) fun j ↦ once T z (j+1) g xs
  ⟨all.value,all.steps + (q z+2) + 4⟩

theorem probe_iff (t : Transcript (User (m z))) :
    (probe T z t.dag t.log).value = true ↔
      ∀ d, 0 < d → d ≤ q z+2 → BeePred t.dag d t.log → Fits T z d t := by
  simp only [probe,Cost.every_true,mem_range,once_iff]
  constructor
  · rintro yes (_|d) pos upper
    · omega
    exact yes d upper
  exact fun yes d lt ↦ yes (d+1) (Nat.succ_pos _) lt

theorem probe_nil (g : DAG) : (probe T z g []).value = true := by
  apply (probe_iff T z ⟨g,[],false,false⟩).mpr
  exact fun d _ _ _ ↦ ⟨⟨0,T.positive z⟩,blank rfl⟩

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows.Audit
