module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsFrontier

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

theorem StableLog.views {U : Type} {g d : DAG} {front qs : List (Query U)} {Q : Nat}
    (ok : StableLog g d front qs) (len : front.length ≤ Q) : Cost.ViewBound front Q := by
  intro x s leak
  apply le_trans (Finset.card_le_card (ok.leak x s leak))
  unfold generated
  apply le_trans (Finset.card_filter_le _ _)
  apply le_trans (List.toFinset_card_le _)
  rw [List.length_map]
  exact (List.length_filterMap_le _ _).trans len

namespace Observe.Windows

open List
open Cost (Tick ViewBound)
open IdealSecret SingleChallenge Wide Wide.Select

variable {m q d k n : Nat} {g : DAG} {qs : List (Query (User m))}
    {t : Transcript (User m)}

open Phase.Learning.BatchFit.Prune.Filtered.Meter (mark_value mark_steps checkCost)
open Phase.Traffic.Frontier.Work (replay_steps)

def examine (q d : Nat) (qs : List (Query (User m))) : Tick Bool :=
  let front := cut d 0 qs
  let view := decode front.value
  let pass := Phase.Learning.BatchFit.Prune.Filtered.Meter.mark q d view.value
  ⟨pass.value.1,front.steps+view.steps+pass.steps+6⟩

theorem examine_iff (q d : Nat) (qs : List (Query (User m))) :
    (examine q d qs).value = true ↔ Ready q d (latest d qs) := by
  simp only [examine,cut_latest,decode_value,mark_value]
  rfl

def audit (q : Nat) (qs : List (Query (User m))) : Tick Bool :=
  let answer := Cost.every (List.range (q+2)) (fun j ↦ examine q (j+1) qs)
  ⟨answer.value,answer.steps+4*(q+2)+5⟩

theorem audit_iff (q : Nat) (qs : List (Query (User m))) :
    (audit q qs).value = true ↔ ∀ d, 0 < d → d ≤ q+2 → Ready q d (latest d qs) := by
  simp only [audit,Cost.every_true,List.mem_range,examine_iff]
  constructor
  · intro ok d pos le
    cases d with
    | zero => exact (Nat.lt_irrefl _ pos).elim
    | succ i => exact ok i le
  exact fun ok i lt ↦ ok (i+1) (Nat.succ_pos i) lt

def stopped (q k : Nat) (qs : List (Query (User m))) : Tick Bool :=
  let front := cut k 1 qs
  let yes := audit q front.value
  ⟨!yes.value,front.steps+yes.steps+4⟩

def examinePrice (m q : Nat) :=
  cutPrice (q+1) + (15*(q+1)+1+5) + checkCost m q + 6

def auditPrice (m q : Nat) := Cost.scanBound (q+2) (examinePrice m q) + 4*(q+2) + 5

def stopPrice (m q : Nat) := cutPrice (q+1) + auditPrice m q + 4

theorem examine_steps (d : Nat) (len : qs.length ≤ q+1) (views : ViewBound qs (q+1)) :
    (examine q d qs).steps ≤ examinePrice m q := by
  have short := (latest_pre d qs).length_le.trans len
  have dec : (decode (latest d qs)).steps ≤ 15*(q+1)+1+5 := by
    simp only [decode,replay_steps]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ short) _) _
  simp only [examine,cut_latest]
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add (Nat.add_le_add (cut_steps d 0 len views) dec)
  rw [decode_value]
  exact mark_steps q d _ short (fun x s leak ↦ views x s ((latest_pre d qs).subset leak))

theorem audit_steps (len : qs.length ≤ q+1) (views : ViewBound qs (q+1)) :
    (audit q qs).steps ≤ auditPrice m q :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (Cost.every_steps List.length_range.le (fun _ _ ↦ examine_steps _ len views)) _) _

theorem stop_steps (k : Nat) (len : qs.length ≤ q+1) (views : ViewBound qs (q+1)) :
    (stopped q k qs).steps ≤ stopPrice m q := by
  simp only [stopped,cut_margin]
  apply Nat.add_le_add_right _ 4
  exact Nat.add_le_add (cut_steps k 1 len views)
    (audit_steps ((margin_pre k qs).length_le.trans len)
      (fun x s leak ↦ views x s ((margin_pre k qs).subset leak)))

theorem audit_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ auditPrice (m z) (q z)) :=
  let n := pq.add (PolyBound.const 1)
  let r := pq.add (PolyBound.const 2)
  let dec := (((PolyBound.const 15).mul n).add (PolyBound.const 1)).add (PolyBound.const 5)
  let inspectCost := Cost.poly_of_le (price_poly pm pq)
    (q := fun z ↦ checkCost (m z) (q z)) (fun _ ↦ by unfold price; omega)
  let inspect := (((cut_poly n).add dec).add inspectCost).add (PolyBound.const 6)
  ((Cost.scan_poly r inspect).add ((PolyBound.const 4).mul r)).add (PolyBound.const 5)

theorem stop_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ stopPrice (m z) (q z)) :=
  ((cut_poly (pq.add (PolyBound.const 1))).add (audit_poly pm pq)).add (PolyBound.const 4)

variable {P : Suite} {Ω : Type}
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n m) (b : Bool)

theorem audit_prefix (sub : qs <+: ((D.derived f).game.run A k w ω).log)
    (len : qs.length ≤ q+1) : (audit q qs).value = true ↔ Passes q qs :=
  (audit_iff _ _).trans (passes_latest D f k ω w A sub len).symm

theorem audit_run (lim : Game.QueryBound A (q+1)) :
    (audit q ((D.derived f).game.run A k w ω).log).value = true ↔
      (D.derived f).game.run ((protect (probe m q)).apply b A) k w ω =
        (D.derived f).game.run A k w ω :=
  (audit_prefix D f k ω w A (prefix_refl _) (lim.length _ _ _ _)).trans
    (unchanged D f k ω w A b lim).symm

theorem stopped_iff (lim : Game.QueryBound A (q+1)) :
    let t := (D.derived f).game.run A k w ω
    let z := (D.derived f).game.run ((protect (probe m q)).apply b A) k w ω
    (stopped q k t.log).value = true ↔ Live.Monitor.Early k t z := by
  refine Iff.trans ?_ (early_margin D f k ω w A b lim).symm
  rw [← audit_prefix D f k ω w A (margin_pre _ _)
    ((margin_pre _ _).length_le.trans (lim.length _ _ _ _))]
  simp only [stopped,cut_margin,Bool.not_eq_true,Bool.not_eq_true']

theorem measured (lim : Game.QueryBound A (q+1)) :
    let t := (D.derived f).game.run A k w ω
    (audit q t.log).steps ≤ auditPrice m q ∧ (stopped q k t.log).steps ≤ stopPrice m q := by
  have len := lim.length (D.derived f).game k w ω
  have views := (stable_log_derived D k ω w A f (prefix_refl _)).views len
  exact ⟨audit_steps len views,stop_steps k len views⟩

end Observe.Windows

end Proofs.BeeKEM.Security.Live.Agreement
