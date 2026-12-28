module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFilterCause

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open TracePlan
open Cost (Tick ViewBound someOf someOf_steps scanBound scan_poly)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits some_value)

namespace RosterTest

variable {i : Slot q} {t : Transcript (User m)} {hh : 0 < h} {k N : Nat}
    {b : User m} {s : View} {R : Tables m} {a : Fin 3}

open AncestorCheck (measureAge measureAge_value age)

def Found (k : Nat) (i : Slot q) (t : Transcript (User m)) (a : Fin 3) : Prop :=
  ∃ b, Sum.inl b ∈ roster i t ∧ ∃ s, Query.compromise b s ∈ t.log ∧ Cause k i t b s a

def probe (k : Nat) (i : Slot q) (t : Transcript (User m)) (R : Tables m)
    (a : Fin 3) (p : User m × View) : Tick Bool :=
  let on := initial i t p.1
  let num := measureAge R p.1 p.2 (none : Option (Slot q))
  let side := AncestorCheck.stage R t.dag i p.1 p.2
  ⟨on.value && (decide (num.value < k) && decide (side.value = a)),
    on.steps + num.steps + side.steps + 7⟩

def scan (k : Nat) (i : Slot q) (t : Transcript (User m)) (a : Fin 3) : Tick Bool :=
  let tab := extract t.log
  let answer := someOf tab.value.leaks (probe k i t tab.value a)
  ⟨answer.value,tab.steps+answer.steps+2⟩

theorem probe_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (pos : 0 < k) (leak : Query.compromise b s ∈ t.log) :
    (probe k i t (records t.log) a (b,s)).value = true ↔
      Sum.inl b ∈ roster i t ∧ Cause k i t b s a := by
  simp only [probe,Bool.and_eq_true,initial_iff,decide_eq_true_eq,measureAge_value,age]
  exact and_congr_right fun on ↦ cause_iff run hit pos on leak

theorem scan_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (pos : 0 < k) :
    (scan k i t a).value = true ↔ Found k i t a := by
  have eq : (records t.log).leaks = Scan.leaks t.log := rfl
  simp only [scan,extract_value,eq,Cost.someOf_true,Prod.exists,Scan.mem_leaks]
  constructor
  · rintro ⟨b,s,leak,mem⟩
    obtain ⟨on,bad⟩ := (probe_iff run hit pos leak).mp mem
    exact ⟨b,on,s,leak,bad⟩
  rintro ⟨b,on,s,leak,bad⟩
  exact ⟨b,s,leak,(probe_iff run hit pos leak).mpr ⟨on,bad⟩⟩

end RosterTest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
