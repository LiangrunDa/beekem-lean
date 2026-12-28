module

public import Proofs.BeeKEM.Security.PhaseTrafficScanAuditProbe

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

def price (m q L p u : Nat) : Nat :=
  Cost.scanBound (q+2) (Cost.checkBound (q+1) (q+1)+u+p+cost m q L p u+8) + (q+2) + 4

theorem probe_steps {p u : Nat} (g : DAG) (xs : List (Query (User (m z))))
    (timed : ∀ d, 1 ≤ d → (T.routine z d).steps ≤ u ∧ (T.read z d).steps ≤ p ∧
      (T.routine z d).value.Within u ∧ (T.read z d).value.Within p)
    (len : xs.length ≤ q z+1) (views : ViewBound xs (q z+1)) :
    (probe T z g xs).steps ≤ price (m z) (q z) (L z) p u := by
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Cost.every_steps (le_of_eq length_range)
  intro j _
  obtain ⟨x,y,a,b⟩ := timed (j+1) (Nat.succ_pos _)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Cost.check_steps len views) x) y)
    (inspect_steps (T.positive z) _ _ _ ⟨g,xs,false,false⟩ a b len views)) _

theorem price_poly {p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (m z) (q z) (L z) (p z) (u z)) :=
  let n := pq.add (PolyBound.const 1)
  let n' := pq.add (PolyBound.const 2)
  let one := ((((Cost.check_poly n n).add pu).add pp).add (cost_poly pm pq pl pp pu)).add
    (PolyBound.const 8)
  ((Cost.scan_poly n' one).add n').add (PolyBound.const 4)

theorem fast (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) (ok : T.Fast) :
    ∃ f, PolyBound f ∧ ∀ z (R : Type), (protect (R := R) (probe T z)).Within (q z+1) (f z) := by
  obtain ⟨p,u,pp,pu,timed⟩ := ok
  refine ⟨_,protect_poly (pq.add (PolyBound.const 1)) (price_poly pm pq pl pp pu),?_⟩
  exact fun z R ↦ protect_within R fun g xs ↦ probe_steps T z g xs (timed z)

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows.Audit
