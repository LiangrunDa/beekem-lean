module

public import Proofs.BeeKEM.Security.SelectLevelsAncestorCheckAtom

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

abbrev Candidate (m q : Nat) := PrefixClock.Entry m × Option (Slot q)

def stage (R : Tables m) (g : DAG) (i : Slot q) (x : User m) (s : View) : Tick (Fin 3) :=
  let on := PrefixClock.sees R s
  let complete := PrefixClock.complete R g i x s
  ⟨if on.value then if complete.value then 2 else 1 else 0,on.steps+complete.steps+3⟩

def allowed (a : Option (Slot q)) (r : Fin 3) : Bool :=
  a.isNone || decide (r = 1)

def Step (k : Nat) (i : Slot q) (t : Transcript (User m)) (x : User m) (s : View)
    (r : Fin 3) : Prop :=
  (r = 0 ∧ ¬ visible t s) ∨
  (r = 1 ∧ visible t s ∧ counter t.log s x < atSlot t i x) ∨
  (r = 2 ∧ atSlot t i x + k ≤ counter t.log s x)

theorem stage_step (log : EntryLog t.dag t.log) (hit : Screen.Accept k i.val t)
    (leak : Query.compromise x s ∈ t.log) :
    Step k i t x s (stage (records t.log) t.dag i x s).value := by
  simp only [stage]
  split
  · next yes =>
    have on := PrefixClock.sees_iff.mp yes
    split
    · next full =>
      have le := (PrefixClock.complete_iff log hit.2.2 leak).mp full
      exact .inr (.inr ⟨rfl,((Turns.checkpoint hit).gap log hit.1.1 leak on).resolve_left le.not_gt⟩)
    · next low =>
      exact .inr (.inl ⟨rfl,on,not_le.mp ((PrefixClock.complete_iff log hit.2.2 leak).not.mp low)⟩)
  · next off => exact .inl ⟨rfl,PrefixClock.sees_iff.not.mp off⟩

theorem allowed_clash (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (leak : Query.compromise x s ∈ t.log) {a : Option (Slot q)}
    (bad : clash (required hh i t) t k x s a) :
    allowed a (stage (records t.log) t.dag i x s).value = true := by
  cases a with
  | none => rfl
  | some j =>
    obtain ⟨pos,low⟩ := Turns.held_early run hit leak ((held_iff run.log leak).mp bad)
    have on := PrefixClock.sees_iff.mpr (Timing.counter_seen pos)
    have miss := (PrefixClock.complete_iff run.log hit.2.2 leak).not.mpr low.not_ge
    simp [stage,on,miss,allowed]

def stageFee (N : Nat) := scanBound N 2 + scanBound N 7 + 3

theorem stage_steps (ok : Meter.Log.Fits R N) (g : DAG) (i : Slot q)
    (x : User m) (s : View) : (stage R g i x s).steps ≤ stageFee N := by
  unfold stage PrefixClock.sees PrefixClock.complete stageFee
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add
  · apply Cost.someOf_steps ok.updates
    exact fun _ _ ↦ le_rfl
  apply Cost.every_steps ok.updates
  exact fun _ _ ↦ le_rfl

theorem stage_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ stageFee (N z)) :=
  ((scan_poly pn (PolyBound.const 2)).add (scan_poly pn (PolyBound.const 7))).add
    (PolyBound.const 3)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.AncestorCheck
