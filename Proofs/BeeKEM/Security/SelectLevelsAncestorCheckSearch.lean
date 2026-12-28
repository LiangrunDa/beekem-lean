module

public import Proofs.BeeKEM.Security.SelectLevelsAncestorCheckProbe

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

open Wide.Select.Meter (first first_steps first_value)

def candidates (R : Tables m) (q : Nat) : List (Candidate m q) :=
  R.leaks.zipIdx ×ˢ (none :: (List.finRange (q+1)).map some)

theorem mem_candidates {a : Candidate m q} :
    a ∈ candidates R q ↔ R.leaks[a.1.2]? = some a.1.1 := by
  rcases a with ⟨e,_|j⟩ <;>
    simp [candidates,List.mem_product,List.mem_zipIdx_iff_getElem?]

theorem amount (R : Tables m) (q : Nat) :
    (candidates R q).length = R.leaks.length * (q+2) := by
  unfold candidates
  rw [List.length_product,List.length_zipIdx,List.length_cons,
    List.length_map,List.length_finRange]

def search (M : Profile m q) (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    Tick (Option (Candidate m q)) :=
  let r := extract t.log
  let L := candidates r.value q
  let res := Wide.Select.Meter.first (probe r.value t.dag M k i) L
  ⟨res.value,r.steps+r.value.leaks.length*3+(q+2)*3+L.length*4+res.steps+5⟩

theorem search_value (M : Profile m q) (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    (search M k i t).value = (candidates (records t.log) q).find?
      (fun a ↦ (probe (records t.log) t.dag M k i a).value) := by
  simp only [search,extract_value,first_value]

def Match (M : Profile m q) (k : Nat) (i : Slot q) (t : Transcript (User m))
    (a : Candidate m q) : Prop :=
  (Scan.leaks t.log)[a.1.2]? = some a.1.1 ∧ clash M t k a.1.1.1 a.1.1.2 a.2 ∧
    allowed a.2 (stage (records t.log) t.dag i a.1.1.1 a.1.1.2).value = true

theorem found {a : Candidate m q} (yes : (search M k i t).value = some a) :
    Match M k i t a := by
  rw [search_value] at yes
  have on := List.find?_some yes
  exact ⟨mem_candidates.mp (List.mem_of_find?_eq_some yes),probe_iff.mp on⟩

theorem Match.leak {a : Candidate m q} (yes : Match M k i t a) :
    Query.compromise a.1.1.1 a.1.1.2 ∈ t.log :=
  Scan.mem_leaks.mp (List.mem_iff_getElem?.mpr ⟨a.1.2,yes.1⟩)

theorem none_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    (search (required hh i t) k i t).value = none ↔
    (required hh i t).leaves.OutsideWallet t.log k := by
  rw [search_value,List.find?_eq_none,outside_iff]
  simp only [mem_candidates,probe_iff]
  constructor
  · intro all x s leak u bad
    obtain ⟨r,eq⟩ := List.mem_iff_getElem?.mp (Scan.mem_leaks.mpr leak)
    exact all (((x,s),r),u) eq ⟨bad,allowed_clash run hit leak bad⟩
  intro safe a eq yes
  exact safe _ _ (Scan.mem_leaks.mp (List.mem_iff_getElem?.mpr ⟨a.1.2,eq⟩)) _ yes.1

def searchFee (q N : Nat) := extractBound N + N*3 + (q+2)*3 + N*(q+2)*4 +
  scanBound (N*(q+2)) (probeFee N) + 5

theorem search_steps (M : Profile m q) (k : Nat) (i : Slot q) (len : t.log.length ≤ N)
    (views : ViewBound t.log N) : (search M k i t).steps ≤ searchFee q N := by
  have ok := fits len views
  have size := (amount (records t.log) q).trans_le (Nat.mul_le_mul_right _ ok.leaks)
  simp only [search,extract_value,searchFee]
  apply Nat.add_le_add_right _ 5
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add (extract_steps len) (Nat.mul_le_mul_right _ ok.leaks)) _)
      (Nat.mul_le_mul_right _ size)
  apply first_steps size
  exact fun a mem ↦ probe_steps ok _ _ _ _ a
    (List.mem_iff_getElem?.mpr ⟨_,mem_candidates.mp mem⟩)

theorem search_poly {q N : Nat → Nat} (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ searchFee (q z) (N z)) :=
  let three := PolyBound.const 3
  let len := pq.add (PolyBound.const 2)
  let card := pn.mul len
  (((((extract_poly pn).add (pn.mul three)).add (len.mul three)).add
    (card.mul (PolyBound.const 4))).add (scan_poly card (probe_poly pn))).add (PolyBound.const 5)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.AncestorCheck
