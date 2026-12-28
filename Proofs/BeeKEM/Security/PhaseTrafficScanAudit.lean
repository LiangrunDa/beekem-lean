module

public import Proofs.BeeKEM.Security.PhaseTrafficScanIntervals
public import Proofs.BeeKEM.Security.PhaseTrafficPrefixAudit
public import Proofs.BeeKEM.Security.LiveAgreementWindowsRun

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

variable {m q L W p u k : Nat} {F : Feature m q W} {D : Online m q L}
    (pos : 0 < L) (v : Routine D) (a : Feature.Program F)
    (k : Nat) (t : Transcript (User m))

def inspect : Tick Bool :=
  let table := load a k t
  let result := (Program.scan pos (query v)).assess table.value
  ⟨result.value.2,table.steps + result.steps + 3⟩

theorem inspect_iff : (inspect pos v a k t).value = true ↔ ∃ i, Between F k D i t := by
  simp only [inspect,load_value,Program.assess_value,Palette.check_iff]
  rw [Palette.scan_iff]
  exact exists_congr fun _ ↦ fit_iff

def cost (m q L p u : Nat) :=
  loadCost m q p + Program.assessCost m q (Program.scanCost m q L (u+8)) + 3

theorem inspect_steps (table : v.Within u) (field : a.Within p)
    (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (inspect pos v a k t).steps ≤ cost m q L p u :=
  Nat.add_le_add_right (Nat.add_le_add (load_steps a k t field len views)
    ((Program.scan pos (query v)).assess_steps
      (Program.scan_within pos _ (query_bound table)) _)) 3

theorem cost_poly {m q L p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ cost (m z) (q z) (L z) (p z) (u z)) :=
  ((load_poly pm pq pp).add (Program.assess_poly pm pq
    (Program.scan_poly pm pq pl (pu.add (PolyBound.const 8))))).add (PolyBound.const 3)

variable {k t} {i : Fin L}

theorem smaller {j : Nat} (le : j ≤ k) (ok : Between F k D i t) :
    Between F j D i t := by
  refine ⟨ok.initial,ok.row,?_⟩
  rw [Scan.limits_iff]
  exact fun _ mem ↦ le.trans (Scan.limits_iff.mp ok.wallet _ mem)

theorem uncap (len : t.log.length ≤ q+1) (ok : Between F (cap (q+1) k) D i t) :
    Between F k D i t := by
  have go (x : User m) (w : View) (j : Nat) :
      cap (q+1) k ≤ Scan.issuedAfter t.log w x j → k ≤ Scan.issuedAfter t.log w x j := by
    intro le
    exact (min_le_iff.mp le).resolve_right
      (Nat.lt_succ_of_le (Scan.issuedAfter_bound.trans len)).not_ge
  refine ⟨ok.initial,ok.row,?_⟩
  intro x w leak
  obtain ⟨initial,rows⟩ := ok.wallet _ _ leak
  rw [← Scan.after_adds] at initial ⊢
  exact ⟨fun yes ↦ go _ _ _ (initial yes),fun _ mark mem up ↦ go _ _ _ (rows _ mark mem up)⟩

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows.Audit
