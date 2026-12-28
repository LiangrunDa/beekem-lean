module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsChronoPrefix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Chrono

open IdealSecret SingleChallenge Wide Wide.Select Wide.Select.Timing
open Wide.Select.Common.Pack
open Neighborhood (Coord value)
open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune

variable {m q k d W n L : Nat} {i j a b : Wide.Slot q} {x : User m}
    {s : View} {t v : Trace m} {c : Coord m q}

open Cost (Tick scanBound)
open Wide.Select.Common.Pack.Meter (Routine)
open Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Filtered
open VCD.Input.Training

def inspect (z : Index m q d) (c : Coord m q) (l : Fin d) : Tick Bool :=
  ⟨contains ((parse z).2 l) c,2*d+40⟩

def read (z : Index m q d) (c : Coord m q) : Tick Bool :=
  let any := Cost.someOf (List.finRange d) (inspect z c)
  ⟨if (parse z).1 then any.value else !any.value,any.steps+6*d+14⟩

theorem read_value (z : Index m q d) (c : Coord m q) :
    (read z c).value = bit z c := by
  have hit : (Cost.someOf (List.finRange d) (inspect z c)).value = marked (parse z).2 c := by
    apply Bool.eq_iff_iff.mpr
    simp only [Cost.someOf_true,marked,List.any_eq_true,inspect]
  simp only [bit,read,test,hit]

def price (d : Nat) := scanBound d (2*d+40)+6*d+14

theorem read_cost (z : Index m q d) (c : Coord m q) : (read z c).steps ≤ price d :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (Cost.someOf_steps (f := inspect z c) (p := 2*d+40) List.length_finRange.le (fun _ _ ↦ le_rfl)) (6*d)) 14

def routine (m q d : Nat) : Routine (online m q d) where
  initial z x := read z (.inl x)
  read z i _ := Chrono.read z (.inr i)
  initial_value _ _ := read_value _ _
  read_value _ _ _ := Chrono.read_value _ _

theorem within (m q d : Nat) : (routine m q d).Within (price d) :=
  ⟨fun _ _ ↦ read_cost _ _,fun _ _ _ _ _ ↦ read_cost _ _⟩

section Family

variable (m q : Nat → Nat) (d : Nat)

def book : Book m q (fun z ↦ size (m z) (q z) d) (fun _ ↦ 1) where
  positive _ := positive ..
  rows _ z _ := online (m z) (q z) d
  field _ z _ := VCD.Input.Ordinary.observation (m z) (q z)
  routine _ z _ := ⟨routine (m z) (q z) d,4⟩
  read _ z _ := ⟨Panel.Meter.field (m z) (q z),1⟩

theorem fast : (book m q d).Fast := by
  refine ⟨_,_,PolyBound.const 1,PolyBound.const (price d),?_⟩
  intro j z a _
  refine ⟨?_,le_rfl,within _ _ _,fun _ _ _ _ ↦ le_rfl⟩
  change 4 ≤ price d
  unfold price
  omega

theorem fit {j z a : Nat} (t : Trace (m z)) :
    (book m q d).Fits j z a t ↔ Fits d (q z) a t :=
  fits_iff (VCD.Input.Ordinary.observation _ _)

end Family

section Actors

open Phase Phase.Private
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat}
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q) (d : Nat)

theorem all_iff :
    (book m q d).All hh S f r X ↔
      ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
        ∀ t ∈ Cross.Projection.histories hh S f X j.val z a, Fits d (q z) a t := by
  constructor
  · rintro all z a lo hi j _ ⟨ω,rfl⟩
    exact (fit _ _ _ _).mp (all z a lo hi j ω)
  intro all z a lo hi j ω
  exact (fit _ _ _ _).mpr (all z a lo hi j _ (Set.mem_range_self ω))

theorem all_of_delivery
    (guard : ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
      ∀ t ∈ Cross.Projection.histories hh S f X j.val z a,
      ∀ x s, Query.compromise x s ∈ t.log → ∀ i : Wide.Slot (q z),
        Common.Targets (Common.all (m z)) t.log i → Through t.log s (i.val+1) ∧ Initial t x s) :
    (book m q 1).All hh S f r X := by
  apply (all_iff hh S f X 1).mpr
  intro z a lo hi j t ht
  obtain ⟨log,safe⟩ := Cross.Projection.history_log hh S f X j.val z a t ht
  exact through log safe (guard z a lo hi j t ht)

end Actors

end Observe.Windows.Chrono

end Proofs.BeeKEM.Security.Live.Agreement
