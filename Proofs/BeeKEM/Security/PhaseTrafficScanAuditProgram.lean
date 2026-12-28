module

public import Proofs.BeeKEM.Security.PhaseTrafficScanAuditLatest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows.Audit

open Wide IdealSecret SingleChallenge
open Agreement.Observe (protect)
open List

variable {m q L W : Nat → Nat} (T : Family m q L W) (z : Nat)

open Agreement.Observe (protect_iff protect_early_iff stable_between)
open Agreement.Observe.Windows (latest latest_pre latest_top latest_safe margin margin_pre
  margin_safe restored)

open Cost (Tick ViewBound)
open Agreement.Observe.Windows (cut decode decode_value cut_latest cut_margin cutPrice
  cut_steps cut_poly)
open Traffic.Frontier.Work (replay_steps)

def examine (d : Nat) (xs : List (Query (User (m z)))) : Tick Bool :=
  let front := cut d 0 xs
  let view := decode front.value
  let v := T.routine z d
  let a := T.read z d
  let ok := inspect (T.positive z) v.value a.value d view.value
  ⟨ok.value,front.steps+view.steps+v.steps+a.steps+ok.steps+8⟩

theorem examine_iff (d : Nat) (xs : List (Query (User (m z)))) :
    (examine T z d xs).value = true ↔ Fits T z d (Agreement.Observe.Windows.entry (latest d xs)) := by
  simp only [examine,cut_latest,decode_value,inspect_iff,Fits]

def audit (xs : List (Query (User (m z)))) : Tick Bool :=
  let all := Cost.every (range (q z+2)) fun j ↦ examine T z (j+1) xs
  ⟨all.value,all.steps+4*(q z+2)+5⟩

theorem audit_iff (xs : List (Query (User (m z)))) :
    (audit T z xs).value = true ↔ Good T z xs := by
  simp only [audit,Cost.every_true,mem_range,examine_iff,Good]
  constructor
  · rintro yes (_|d) pos upper
    · omega
    exact yes d upper
  exact fun yes d lt ↦ yes (d+1) (Nat.succ_pos _) lt

def stopped (k : Nat) (xs : List (Query (User (m z)))) : Tick Bool :=
  let front := cut k 1 xs
  let pass := audit T z front.value
  ⟨!pass.value,front.steps+pass.steps+4⟩

theorem stopped_iff (k : Nat) (xs : List (Query (User (m z)))) :
    (stopped T z k xs).value = true ↔ ¬ Good T z (margin k xs) := by
  rw [← audit_iff]
  simp [stopped,cut_margin]

def examinePrice (m q L p u : Nat) :=
  cutPrice (q+1) + (15*(q+1)+1+5) + u + p + cost m q L p u + 8

def auditPrice (m q L p u : Nat) :=
  Cost.scanBound (q+2) (examinePrice m q L p u) + 4*(q+2)+5

def stopPrice (m q L p u : Nat) := cutPrice (q+1) + auditPrice m q L p u + 4

variable {xs : List (Query (User (m z)))} {p u : Nat}
    (timed : ∀ d, 1 ≤ d → (T.routine z d).steps ≤ u ∧ (T.read z d).steps ≤ p ∧
      (T.routine z d).value.Within u ∧ (T.read z d).value.Within p)

include timed in
theorem examine_steps (d : Nat) (pos : 0 < d) (len : xs.length ≤ q z+1)
    (views : ViewBound xs (q z+1)) :
    (examine T z d xs).steps ≤ examinePrice (m z) (q z) (L z) p u := by
  have short := (latest_pre d xs).length_le.trans len
  have dec : (decode (latest d xs)).steps ≤ 15*(q z+1)+1+5 := by
    simp only [decode,replay_steps]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ short) _) _
  obtain ⟨a,b,c,h⟩ := timed d pos
  simp only [examine,cut_latest]
  apply Nat.add_le_add_right _ 8
  apply Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (cut_steps d 0 len views) dec) a) b)
  rw [decode_value]
  exact inspect_steps (T.positive z) _ _ d _ c h short
    (fun x s leak ↦ views x s ((latest_pre d xs).subset leak))

include timed in
theorem audit_steps (len : xs.length ≤ q z+1) (views : ViewBound xs (q z+1)) :
    (audit T z xs).steps ≤ auditPrice (m z) (q z) (L z) p u :=
  Nat.add_le_add_right (Nat.add_le_add_right (Cost.every_steps List.length_range.le
    (fun j _ ↦ examine_steps T z timed (j+1) (Nat.succ_pos _) len views)) _) _

include timed in
theorem stop_steps (k : Nat) (len : xs.length ≤ q z+1) (views : ViewBound xs (q z+1)) :
    (stopped T z k xs).steps ≤ stopPrice (m z) (q z) (L z) p u := by
  simp only [stopped,cut_margin]
  apply Nat.add_le_add_right _ 4
  exact Nat.add_le_add (cut_steps k 1 len views)
    (audit_steps T z timed ((margin_pre _ _).length_le.trans len)
      (fun x s leak ↦ views x s ((margin_pre k xs).subset leak)))

theorem audit_poly {p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ auditPrice (m z) (q z) (L z) (p z) (u z)) :=
  let n := pq.add (PolyBound.const 1)
  let r := pq.add (PolyBound.const 2)
  let dec := (((PolyBound.const 15).mul n).add (PolyBound.const 1)).add (PolyBound.const 5)
  let one := (((((cut_poly n).add dec).add pu).add pp).add (cost_poly pm pq pl pp pu)).add
    (PolyBound.const 8)
  ((Cost.scan_poly r one).add ((PolyBound.const 4).mul r)).add (PolyBound.const 5)

theorem stop_poly {p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ stopPrice (m z) (q z) (L z) (p z) (u z)) :=
  ((cut_poly (pq.add (PolyBound.const 1))).add (audit_poly pm pq pl pp pu)).add (PolyBound.const 4)

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows.Audit
