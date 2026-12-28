module

public import Proofs.BeeKEM.Security.VisibleRouteFiltered

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Cost (Tick ViewBound scanBound scan_poly)
open Wide.Select.Meter (first_value first_steps)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits)
open Transfer.Output

variable {m q : Nat → Nat}

def hidden (u : Many.Test m q) (b : ∀ z, User (m z)) : Many.Test m q :=
  fun z k i t ↦ u z k i t ∧
    ∃ s, Query.compromise (b z) s ∈ t.log ∧ ¬ ∃ o ∈ s, IsUpdate t.log o

namespace HiddenClass

variable {M N : Nat} {t : Transcript (User M)}

def probe (R : Tables M) (p : User M × View) : Tick Bool :=
  let seen := PrefixClock.sees R p.2
  ⟨!seen.value,seen.steps + 1⟩

theorem probe_iff {b : User M} {s : View} :
    (probe (records t.log) (b,s)).value = true ↔ ¬ Turns.visible t s := by
  simp only [probe,Bool.not_eq_true',← Bool.not_eq_true,PrefixClock.sees_iff]

def choose (t : Transcript (User M)) : Tick (Option (User M)) :=
  let tab := extract t.log
  let found := Wide.Select.Meter.first (probe tab.value) tab.value.leaks
  ⟨found.value.map Prod.fst,tab.steps + found.steps + 3⟩

theorem selected {b : User M} (eq : (choose t).value = some b) :
    ∃ s, Query.compromise b s ∈ t.log ∧ ¬ ∃ o ∈ s, IsUpdate t.log o := by
  simp only [choose,extract_value,first_value,Option.map_eq_some_iff] at eq
  obtain ⟨⟨x,v⟩,res,rfl⟩ := eq
  have check := List.find?_some res
  exact ⟨v,Scan.mem_leaks.mp (List.mem_of_find?_eq_some res),probe_iff.mp check⟩

theorem clear (eq : (choose t).value = none) : TracePlan.Visible t := by
  simp only [choose,extract_value,first_value,Option.map_eq_none_iff] at eq
  intro b s leak
  by_contra off
  exact List.find?_eq_none.mp eq (b,s) (Scan.mem_leaks.mpr leak) (probe_iff.mpr off)

def bound (N : Nat) := extractBound N + scanBound N (scanBound N 2 + 1) + 3

theorem steps (len : t.log.length ≤ N) (views : ViewBound t.log N) :
    (choose t).steps ≤ bound N := by
  have ok := fits len views
  simp only [choose,extract_value,bound]
  refine Nat.add_le_add_right (Nat.add_le_add (extract_steps len) (first_steps ok.leaks ?_)) _
  intro p _
  refine Nat.add_le_add_right ?_ 1
  apply Cost.someOf_steps ok.updates
  exact fun _ _ ↦ le_rfl

theorem poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ bound (N z)) :=
  let test := (scan_poly pn (PolyBound.const 2)).add (PolyBound.const 1)
  ((extract_poly pn).add (scan_poly pn test)).add (PolyBound.const 3)

def groups (pm : PolyBound m) (pq : PolyBound q) : Grouping m q where
  size z := m z + 2
  poly := pm.add (PolyBound.const 2)
  part z _ _ t := (finSuccEquiv (m z+1)).symm (choose t).value
  code z _ := ⟨fun _ t ↦
    let c := choose t
    ⟨(finSuccEquiv (m z+1)).symm c.value,c.steps + 3⟩,fun _ _ ↦ rfl⟩
  time := ⟨_,(poly (pq.add (PolyBound.const 1))).add (PolyBound.const 3),
    fun _ _ _ _ _ len views ↦ Nat.add_le_add_right (steps len views) 3⟩

variable (u : Many.Test m q) (pm : PolyBound m) (pq : PolyBound q)

def decode (j : Pinned.Choice (groups pm pq)) (z : Nat) : Option (User (m z)) :=
  finSuccEquiv (m z+1) (j z)

def cells : Transfer.Classes u where
  groups := groups pm pq
  part j z k i t := u z k i t ∧ (choose t).value = decode pm pq j z
  sound := by
    intro j z k _ _ i t _ _ yes eq
    refine ⟨yes,?_⟩
    unfold decode
    rw [← eq]
    exact ((finSuccEquiv (m z+1)).apply_symm_apply _).symm

variable (j : Pinned.Choice (cells u pm pq).groups)

def flag (z : Nat) : Bool := (decode pm pq j z).isSome

theorem left :
    Sub (active ((cells u pm pq).part j) (fun z ↦ flag u pm pq j z = true))
      (hidden u (fun z ↦ (decode pm pq j z).getD 0)) := by
  refine ⟨0,?_⟩
  rintro z k _ _ _ i t _ _ ⟨⟨yes,eq⟩,on⟩
  refine ⟨yes,selected (eq.trans ?_)⟩
  unfold flag at on
  change decode pm pq j z = some ((decode pm pq j z).getD 0)
  cases h : decode pm pq j z with
  | none => rw [h] at on; contradiction
  | some b => rfl

theorem right :
    Sub (active ((cells u pm pq).part j) (fun z ↦ flag u pm pq j z = false))
      (filtered u) := by
  refine ⟨0,?_⟩
  rintro z k _ _ _ i t _ _ ⟨⟨yes,eq⟩,off⟩
  refine ⟨yes,clear (eq.trans ?_)⟩
  simpa only [flag,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] using off

end HiddenClass

variable {P : Nat → Suite} {bits h : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {u : Many.Test m q}

theorem flex_split (pm : PolyBound m) (pq : PolyBound q)
    (one : ∀ b : ∀ z, User (m z), Transfer.FlexTarget hh S (hidden u b))
    (two : Transfer.FlexTarget hh S (filtered u)) : Transfer.FlexTarget hh S u := by
  apply (HiddenClass.cells u pm pq).flex pq
  intro j
  exact flex_switch pq (HiddenClass.flag u pm pq j) (HiddenClass.left u pm pq j)
    (HiddenClass.right u pm pq j) (one _) two

theorem raw_split (pm : PolyBound m) (pq : PolyBound q)
    (one : ∀ b : ∀ z, User (m z), Transfer.RawTarget hh S (hidden u b))
    (two : Transfer.RawTarget hh S (filtered u)) : Transfer.RawTarget hh S u := by
  apply (HiddenClass.cells u pm pq).raw pq
  intro j
  exact raw_switch pq (HiddenClass.flag u pm pq j) (HiddenClass.left u pm pq j)
    (HiddenClass.right u pm pq j) (one _) two

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet
