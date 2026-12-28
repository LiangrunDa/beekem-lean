module

public import Proofs.BeeKEM.Security.SelectLevelsAncestorCheckSearch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.AncestorCheck

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound scanBound scan_poly)
open Timing (counter EntryLog)
open Turns (visible atSlot)
open TracePlan (required Feasible)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits later_steps lastAdd_steps laterBound addBound later_poly)
open PrefixClock (Entry)

variable {i j : Slot q} {hh : 0 < h} {k d N : Nat} {t : Transcript (User m)}
    {x : User m} {s : View} {M : Profile m q} {R : Tables m}

open BoundedProfile (least_steps least_value least_some)

theorem recovered (hh : 0 < h) (ok : (BoundedProfile.least h i t).value = some M) :
    Feasible h i t ∧ required hh i t = M := by
  by_cases small : (Replay.anchor t.log).value ≤ q+1
  · rw [least_value hh small] at ok
    split at ok
    next ready => exact ⟨ready,Option.some.inj ok⟩
    contradiction
  simp [BoundedProfile.least,small] at ok

def locate (h k : Nat) (i : Slot q) (t : Transcript (User m)) :
    Tick (Option (Candidate m q)) :=
  let L := BoundedProfile.least h i t
  match L.value with
  | none => ⟨none,L.steps+1⟩
  | some M =>
    let out := search M k i t
    ⟨out.value,L.steps+out.steps+2⟩

theorem locate_found (hh : 0 < h) {a : Candidate m q}
    (yes : (locate h k i t).value = some a) :
    Feasible h i t ∧ Match (required hh i t) k i t a := by
  cases eq : (BoundedProfile.least h i t).value with
  | none => simp [locate,eq] at yes
  | some M =>
    obtain ⟨ready,rfl⟩ := recovered hh eq
    exact ⟨ready,found (by simpa only [locate,eq] using yes)⟩

theorem locate_none (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    (locate h k i t).value = none ↔ (Evidence.byLog q h k t).optimal.keep i = h := by
  have ready := run.ready hit
  have eq := least_some hh (Family.FinalTests.anchor_bound run) ready
  simp only [locate,eq,none_iff run hit,TracePlan.full_iff hh,ready,true_and]

def locateFee (m q h : Nat) := BoundedProfile.fee m q h + searchFee q (q+1) + 2

theorem locate_steps (h k : Nat) (i : Slot q) (len : t.log.length ≤ q+1)
    (views : ViewBound t.log (q+1)) : (locate h k i t).steps ≤ locateFee m q h := by
  have b := least_steps h i len views
  unfold locate locateFee
  dsimp only
  split
  · exact Nat.add_le_add (b.trans (Nat.le_add_right _ _)) (by decide : 1 ≤ 2)
  exact Nat.add_le_add_right (Nat.add_le_add b (search_steps _ _ _ len views)) 2

theorem locate_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ locateFee (m z) (q z) (h z)) :=
  ((BoundedProfile.poly pm pq ph).add (search_poly pq (pq.add (PolyBound.const 1)))).add
    (PolyBound.const 2)

def audit (h k : Nat) (i : Slot q) (t : Transcript (User m)) : Tick Bool :=
  let res := locate h k i t
  let mark := Grow.marked i t
  ⟨mark.value && res.value.isSome,mark.steps+res.steps+2⟩

theorem audit_value :
    EndFilter.scored (audit h k i) k t ↔
      Screen.Accept k i.val t ∧ (locate h k i t).value ≠ none := by
  simp only [EndFilter.scored,audit,Screen.Accept,Bool.and_eq_true,Grow.marked_iff,
    Option.isSome_iff_ne_none,and_assoc]

theorem audit_iff (run : Replay.RealLog q hh k t) :
    EndFilter.scored (audit h k i) k t ↔ Replay.Mixed.Denied q h k i t := by
  rw [audit_value,Replay.Mixed.Denied]
  refine and_congr_right fun hit ↦ ?_
  rw [ne_eq,locate_none run hit,lt_iff_le_and_ne,and_iff_right (Evidence.optimal_le _ _)]

def auditFee (m q h : Nat) := scanBound (q+1) 4 + scanBound (q+1) 4 + 1 + locateFee m q h + 2

theorem audit_steps (h k : Nat) (i : Slot q) (len : t.log.length ≤ q+1)
    (views : ViewBound t.log (q+1)) : (audit h k i t).steps ≤ auditFee m q h := by
  have mark : (Grow.marked i t).steps ≤ scanBound (q+1) 4 + scanBound (q+1) 4 + 1 := by
    unfold Grow.marked Tick.both
    apply Nat.add_le_add_right _ 1
    apply Nat.add_le_add <;> apply Cost.someOf_steps len <;> exact fun _ _ ↦ le_rfl
  exact Nat.add_le_add_right (Nat.add_le_add mark (locate_steps h k i len views)) _

theorem audit_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ auditFee (m z) (q z) (h z)) :=
  let p := scan_poly (pq.add (PolyBound.const 1)) (PolyBound.const 4)
  (((p.add p).add (PolyBound.const 1)).add (locate_poly pm pq ph)).add (PolyBound.const 2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.AncestorCheck
