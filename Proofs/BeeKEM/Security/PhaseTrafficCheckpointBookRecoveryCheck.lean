module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Recovery

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

variable {lo : Wide.Slot q} {l : View}

namespace Audit

def behind (qs : List (Query (User m))) (v : View) (x : User m) (d : Nat) : Bool :=
  decide (∀ p ∈ Scan.joins qs, p.2.1 = x → p.2.2 ∈ v → p.2.2 < d)

theorem behind_iff :
    behind qs l x d = true ↔ ∀ a ∈ l, ∀ y, Query.add y x a ∈ qs → a < d := by
  simp only [behind,decide_eq_true_eq,Prod.forall,Scan.mem_joins]
  constructor
  · exact fun h a mem y add ↦ h y x a add rfl mem
  rintro h y x a add rfl mem
  exact h a mem y add

def live (t : Trace m) (d : Nat) (x : User m) : Bool :=
  (Check.Eval.root t.dag t.log d x).isSome

theorem live_eq : live t d x = Roster.active t.dag t.log d x := by
  simp only [live,Check.Eval.root_eq,Roster.source,Roster.active,Option.isSome_map]

def fresh (lo : Wide.Slot q) (early : User m → Bool) (t : Trace m) (d : Nat) (x : User m) : Bool :=
  ((!early x) && decide (Check.Eval.root t.dag t.log d x = some none)) ||
  (Scan.updates t.log).any (fun p ↦ decide (p.1 = x ∧ p.2 ∈ t.dag.past d ∧ lo.val+1 ≤ p.2) &&
    ((!early x) || behind t.log (t.dag.past d) x p.2))

theorem fresh_iff : fresh lo early t d x = true ↔ Fresh lo early t d x := by
  simp only [fresh,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    Check.Eval.root_eq,List.any_eq_true,Prod.exists,Scan.mem_updates,behind_iff,Fresh,preMark]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨u,e,rot,⟨rfl,h,le⟩,later⟩
    exact ⟨e,h,le,rot,later⟩
  rintro ⟨e,h,le,rot,later⟩
  exact ⟨_,e,rot,⟨rfl,h,le⟩,later⟩

def sends (lo : Wide.Slot q) (early : User m → Bool) (t : Trace m) (i : Wide.Slot q) : Bool :=
  decide (lo ≤ i ∧ ∀ p ∈ Scan.updates t.log,
    p.2 ∈ t.dag.atEvent (i.val+1) → lo.val+1 ≤ p.2 →
      ∀ x, x ≠ p.1 → live t p.2 x = true → fresh lo early t p.2 x = true)

theorem sends_iff : sends lo early t i = true ↔
    lo ≤ i ∧ ∀ d ∈ t.dag.atEvent (i.val+1), lo.val+1 ≤ d →
      ∀ y, Query.update y d ∈ t.log →
      ∀ x, x ≠ y → Roster.active t.dag t.log d x = true → Fresh lo early t d x := by
  simp only [sends,decide_eq_true_eq,Prod.forall,Scan.mem_updates,live_eq,fresh_iff]
  exact and_congr Iff.rfl ⟨fun h d mem le y up ↦ h y d up mem le,
    fun h y d up mem le ↦ h d mem le y up⟩

def order (t : Trace m) (l : View) (x : User m) (i : Wide.Slot q) : Bool :=
  decide (∀ p ∈ Scan.updates t.log, p.1 = x → p.2 ∈ l →
    p.2 ∉ t.dag.atEvent (i.val+1) → behind t.log l x p.2 = true)

theorem order_iff : order t l x i = true ↔ Timing.JoinsBefore t.dag t.log (i.val+1) l x := by
  simp only [order,decide_eq_true_eq,Prod.forall,Scan.mem_updates,behind_iff,Timing.JoinsBefore]
  constructor
  · exact fun h j mem up ↦ h x j up rfl mem
  rintro h u j up rfl mem
  exact h j mem up

def wallet (lo : Wide.Slot q) (early : User m → Bool) (t : Trace m)
    (i : Wide.Slot q) (x : User m) (l : View) : Bool :=
  decide ((early x = true ∧
    ∀ p ∈ Scan.updates t.log, p.1 = x → p.2 ∈ l → p.2 ≤ lo.val ∨ i.val+1 ≤ p.2) ∨
    (i.val+1 ∈ l ∧ (early x ≠ true → order t l x i = true)))

theorem wallet_iff : wallet lo early t i x l = true ↔
    (early x = true ∧ ∀ d ∈ l, Query.update x d ∈ t.log → d ≤ lo.val ∨ i.val+1 ≤ d) ∨
    (i.val+1 ∈ l ∧ (preMark early x → Timing.JoinsBefore t.dag t.log (i.val+1) l x)) := by
  simp only [wallet,decide_eq_true_eq,Prod.forall,Scan.mem_updates,order_iff,preMark]
  apply or_congr _ Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · exact fun h j mem up ↦ h x j up rfl mem
  rintro h u j up rfl mem
  exact h j mem up

def test (lo : Wide.Slot q) (early : User m → Bool) (t : Trace m) : Bool :=
  decide (∀ i, Common.target (Common.all m) t.log i = true →
    sends lo early t i = true ∧
    ∀ p ∈ Scan.leaks t.log, wallet lo early t i p.1 p.2 = true)

theorem test_iff : test lo early t = true ↔ AtCut lo early t := by
  simp only [test,decide_eq_true_eq,Common.target_iff,sends_iff,Prod.forall,Scan.mem_leaks,
    wallet_iff,AtCut,Delivered,DeliveredTo]
  exact ⟨fun h ↦ ⟨fun i hit ↦ (h i hit).1,fun i hit ↦ (h i hit).2⟩,
    fun h i hit ↦ ⟨h.1 i hit,h.2 i hit⟩⟩

end Audit

end Recovery

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
