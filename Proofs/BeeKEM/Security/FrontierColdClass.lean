module

public import Proofs.BeeKEM.Security.FrontierTraffic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.FrontierBound

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Cost (Tick ViewBound scanBound scan_poly)
open Wide.Select.Meter (first_value first_steps)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits)
open Lottery.Audit (reportBound report_poly readBound read_poly)

variable {m q : Nat → Nat}

def unseen (m q : Nat → Nat) : Many.Test m q := fun _ _ i t ↦ TracePlan.Unseen i t

def blind (q : Nat → Nat) (b : ∀ z, User (m z)) : Many.Test m q :=
  fun z _ i t ↦ Accounting.blind (b z) i t

namespace ColdClass

variable {M Q N : Nat} {i : Slot Q} {t : Transcript (User M)}

def probe (i : Slot Q) (t : Transcript (User M)) (R : Tables M) (p : User M × View) :
    Tick Bool :=
  let on := RosterTest.initial i t p.1
  let seen := PrefixClock.sees R p.2
  ⟨on.value && !seen.value,on.steps + seen.steps + 3⟩

theorem probe_iff {b : User M} {s : View} :
    (probe i t (records t.log) (b,s)).value = true ↔
      Sum.inl b ∈ TracePlan.roster i t ∧ ¬ Turns.visible t s := by
  simp only [probe,Bool.and_eq_true,RosterTest.initial_iff,Bool.not_eq_true',
    ← Bool.not_eq_true,PrefixClock.sees_iff]

def choose (i : Slot Q) (t : Transcript (User M)) : Tick (User M) :=
  let tab := extract t.log
  let found := Wide.Select.Meter.first (probe i t tab.value) tab.value.leaks
  ⟨(found.value.map Prod.fst).getD 0,tab.steps + found.steps + 4⟩

theorem picked (bad : TracePlan.Unseen i t) : Accounting.blind (choose i t).value i t := by
  obtain ⟨b,s,leak,on,dark⟩ := bad
  simp only [choose,extract_value,first_value]
  cases eq : (records t.log).leaks.find? (fun p ↦ (probe i t (records t.log) p).value) with
  | none =>
    exact (List.find?_eq_none.mp eq (b,s) (Scan.mem_leaks.mpr leak)
      (probe_iff.mpr ⟨on,dark⟩)).elim
  | some p =>
    obtain ⟨x,v⟩ := p
    have check := List.find?_some eq
    obtain ⟨yes,off⟩ := probe_iff.mp check
    exact ⟨yes,v,Scan.mem_leaks.mp (List.mem_of_find?_eq_some eq),off⟩

def bound (N Q : Nat) := extractBound N +
  scanBound N (reportBound N Q + readBound N + 8 + scanBound N 2 + 3) + 4

theorem steps (len : t.log.length ≤ N) (views : ViewBound t.log N) (i : Slot Q) :
    (choose i t).steps ≤ bound N Q := by
  have ok := fits len views
  simp only [choose,extract_value,bound]
  refine Nat.add_le_add_right (Nat.add_le_add (extract_steps len) (first_steps ok.leaks ?_)) _
  intro p _
  refine Nat.add_le_add_right (Nat.add_le_add (RosterTest.initial_steps len i p.1) ?_) 3
  apply Cost.someOf_steps ok.updates
  exact fun _ _ ↦ le_rfl

theorem poly {N : Nat → Nat} (pn : PolyBound N) (pq : PolyBound q) :
    PolyBound (fun z ↦ bound (N z) (q z)) :=
  let on := ((report_poly pn pq).add (read_poly pn)).add (PolyBound.const 8)
  let test := (on.add (scan_poly pn (PolyBound.const 2))).add (PolyBound.const 3)
  ((extract_poly pn).add (scan_poly pn test)).add (PolyBound.const 4)

def groups (pm : PolyBound m) (pq : PolyBound q) : Grouping m q where
  size z := m z + 1
  poly := pm.add (PolyBound.const 1)
  part _ _ i t := (choose i t).value
  code _ _ := ⟨choose,fun _ _ ↦ rfl⟩
  time := ⟨_,poly (pq.add (PolyBound.const 1)) pq,
    fun _ _ _ i _ len views ↦ steps len views i⟩

def classes (pm : PolyBound m) (pq : PolyBound q) : Transfer.Classes (unseen m q) where
  groups := groups pm pq
  part := blind q
  sound := by
    intro j z k _ _ i t _ _ bad eq
    change Accounting.blind (j z) i t
    rw [← eq]
    exact picked bad

end ColdClass

variable {P : Nat → Suite} {bits h : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} (pm : PolyBound m)
include pm

theorem flex_blind (pq : PolyBound q)
    (tests : ∀ b : ∀ z, User (m z), Transfer.FlexTarget hh S (blind q b)) :
    Transfer.FlexTarget hh S (unseen m q) :=
  (ColdClass.classes pm pq).flex pq tests

theorem raw_blind (pq : PolyBound q)
    (tests : ∀ b : ∀ z, User (m z), Transfer.RawTarget hh S (blind q b)) :
    Transfer.RawTarget hh S (unseen m q) :=
  (ColdClass.classes pm pq).raw pq tests

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.FrontierBound
