module

public import Proofs.BeeKEM.Security.PhaseTrafficScanAuditCost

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

def clipped : Family m q L W where
  positive := T.positive
  rows z k := T.rows z (cap (q z+1) k)
  field z k := T.field z (cap (q z+1) k)
  routine z k :=
    let V := T.routine z (cap (q z+1) k)
    ⟨V.value,V.steps+4⟩
  read z k :=
    let A := T.read z (cap (q z+1) k)
    ⟨A.value,A.steps+4⟩
  stable z k := T.stable z (cap (q z+1) k)

theorem clip_fast (timed : T.Fast) : (clipped T).Fast := by
  obtain ⟨p,u,pp,pu,each⟩ := timed
  refine ⟨_,_,pp.add (PolyBound.const 4),pu.add (PolyBound.const 4),?_⟩
  intro z k pos
  obtain ⟨a,b,c,d⟩ := each z _ (cap_pos (q z+1) pos)
  exact ⟨Nat.add_le_add_right a 4,Nat.add_le_add_right b 4,
    ⟨fun i a ↦ (c.initial i a).trans (Nat.le_add_right _ _),
     fun i s x l ok ↦ (c.read i s x l ok).trans (Nat.le_add_right _ _)⟩,
    fun i xs len views ↦ (d i xs len views).trans (Nat.le_add_right _ _)⟩

theorem all_iff (t : Transcript (User (m z))) (len : t.log.length ≤ q z+1) :
    (probe T z t.dag t.log).value = true ↔
      ∀ k, 0 < k → BeePred t.dag k t.log → Fits (clipped T) z k t := by
  rw [probe_iff]
  constructor
  · intro go k pos safe
    obtain ⟨i,ok⟩ := go _ (cap_pos (q z+1) pos) (cap_le _ _) ((pred_cap _ _ len).mp safe)
    exact ⟨i,uncap len ok⟩
  intro go d pos le safe
  have ok := go d pos safe
  simpa only [Fits,clipped,cap,min_eq_left le] using ok

variable {P : Suite} {Ω : Type} {n : Nat}
    (D : Data (User (m z)) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n (m z)) (b : Bool)

theorem covered (lim : Game.QueryBound A (q z+1)) (pos : 0 < k) :
    let t := (D.derived f).game.run ((protect (probe T z)).apply b A) k w ω
    BeePred t.dag k t.log → Fits (clipped T) z k t := by
  intro t safe
  have short : t.log.length ≤ q z+1 :=
    (Agreement.Observe.applied_prefix (protect (probe T z)) (D.derived f).game k ω w A b).length_le.trans
      (lim.length _ _ _ _)
  exact (all_iff T z t short).mp
    (Agreement.Observe.protect_run D f k ω w A (probe T z) b (probe_nil T z _)) k pos safe

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows.Audit
