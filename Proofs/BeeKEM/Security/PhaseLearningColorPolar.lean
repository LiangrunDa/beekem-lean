module

public import Proofs.BeeKEM.Security.PhaseLearningColorPrunePoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar

open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord value)
open Pack (Feature Labeling Online)
open Pack.Labeling (Palette Site Limits Buckets)
open HeldOut (Trace)
open Joint (limits)

open Pack.Labeling (coords mem_coords coor)
open Joint (Pair combine)

variable {m q n W k R B : Nat} {F : Feature m q W} {pool : Set (Trace m)}
    {Y : Fin n → Trace m} {x y : Trace m} {c : Coord m q} {b : Bool}

def demand (F : Feature m q W) (k : Nat) (b : Bool) (x y : Trace m)
    (c : Coord m q) : Bool := if b then clash F k y x c else clash F k x y c

theorem opposite :
    demand F k (!b) y x c = demand F k b x y c := by cases b <;> rfl

theorem no_low (nil : x.log = []) : (limits F k x).low c = false := by
  have h : (limits F k x).Fits (fun _ ↦ false) :=
    between_rule_iff.mp (blank (D := Labeling.realize (fun _ : Fin 1 ↦ fun _ ↦ false))
      (F := F) (k := k) (i := 0) nil)
  exact Bool.eq_false_iff.mpr fun yes ↦ Bool.noConfusion ((h c).1 yes)

theorem all_high (nil : x.log = []) : (limits F k x).high c = true := by
  have h : (limits F k x).Fits (fun _ ↦ true) :=
    between_rule_iff.mp (blank (D := Labeling.realize (fun _ : Fin 1 ↦ fun _ ↦ true))
      (F := F) (k := k) (i := 0) nil)
  exact (h c).2 rfl

theorem none_left (nil : x.log = []) : demand F k b x y c = false := by
  cases b <;> simp [demand,clash,no_low nil,all_high nil]

theorem none_right (nil : y.log = []) : demand F k b x y c = false := by
  rw [← opposite,none_left nil]

theorem separate (possible : Possible q k x)
    {z : Trace m} (yes : demand F k true x y c = true)
    (no : demand F k false x z c = true) : False := by
  have h := (Joint.sound_iff (F := F) (k := k) x).mpr possible
  simp only [demand,↓reduceIte,Bool.false_eq_true,clash,Bool.and_eq_true,
    Bool.not_eq_true'] at yes no
  exact Bool.noConfusion ((h c yes.1.1).symm.trans no.2)

def Few (F : Feature m q W) (k R : Nat) (pool : Set (Trace m)) : Prop :=
  ∀ x ∈ pool, Possible q k x ∧ ∃ (b : Bool) (s : Finset (Coord m q)), s.card ≤ R ∧
    ∀ y ∈ pool, ∀ c, demand F k b x y c = true → c ∈ s

def Small (F : Feature m q W) (k R : Nat) (pool : Set (Trace m)) : Prop :=
  ∀ x ∈ pool, Possible q k x ∧ ∃ s : Finset (Coord m q), s.card ≤ R ∧
    ∀ y ∈ pool, ∀ c b, demand F k b x y c = true → c ∈ s

theorem Small.few (ok : Small F k R pool) : Few F k R pool := by
  intro x hx
  obtain ⟨possible,s,few,yes⟩ := ok x hx
  exact ⟨possible,true,s,few,fun y hy c ↦ yes y hy c true⟩

def flag (F : Feature m q W) (k : Nat) (Y : Fin n → Trace m)
    (a : Fin n) (b : Bool) (c : Coord m q) :=
  (List.finRange n).any fun j ↦ demand F k b (Y a) (Y j) c

theorem flag_iff {a : Fin n} :
    flag F k Y a b c = true ↔ ∃ j, demand F k b (Y a) (Y j) c = true := by
  simp [flag]

def active (F : Feature m q W) (k : Nat) (Y : Fin n → Trace m) (a : Fin n) (c : Coord m q) :=
  flag F k Y a true c || flag F k Y a false c

def row (F : Feature m q W) (k : Nat) (Y : Fin n → Trace m) (a : Fin n) (b : Bool) :=
  (coords m q).filter (flag F k Y a b)

theorem mem_row {a : Fin n} : c ∈ row F k Y a b ↔ flag F k Y a b c = true := by
  simp [row]

variable (inside : ∀ a, Y a ∈ Greedy.allowed pool)

include inside in
theorem localize {a : Fin n} (h : flag F k Y a b c = true) :
    Y a ∈ pool ∧ ∃ y ∈ pool, demand F k b (Y a) y c = true := by
  obtain ⟨j,hit⟩ := flag_iff.mp h
  exact ⟨(inside a).resolve_right (fun nil ↦ Bool.noConfusion (hit.symm.trans (none_left nil))),
    Y j,(inside j).resolve_right (fun nil ↦ Bool.noConfusion (hit.symm.trans (none_right nil))),hit⟩

include inside in
theorem disjoint (sound : ∀ x ∈ pool, Possible q k x) {a : Fin n}
    (yes : flag F k Y a true c = true) (no : flag F k Y a false c = true) : False := by
  obtain ⟨hx,_,_,p⟩ := localize inside yes
  obtain ⟨_,_,_,r⟩ := localize inside no
  exact separate (sound _ hx) p r

theorem length_filter {mark : Coord m q → Bool} {s : Finset (Coord m q)}
    (sub : ∀ c, mark c = true → c ∈ s) :
    ((coords m q).filter mark).length ≤ s.card := by
  rw [← List.toFinset_card_of_nodup ((Labeling.coords_nodup _ _).filter _)]
  exact Finset.card_le_card fun c h ↦ sub c (List.mem_filter.mp (List.mem_toFinset.mp h)).2

include inside in
theorem Few.length (ok : Few F k R pool) (a : Fin n) :
    ∃ b, (row F k Y a b).length ≤ R := by
  by_cases hx : Y a ∈ pool
  · obtain ⟨_,b,s,few,yes⟩ := ok _ hx
    refine ⟨b,le_trans (length_filter ?_) few⟩
    intro c on
    obtain ⟨_,y,hy,h⟩ := localize inside on
    exact yes y hy c h
  refine ⟨false,le_trans (length_filter (s := ∅) ?_) (by simp)⟩
  exact fun _ h ↦ (hx (localize inside h).1).elim

include inside in
theorem Small.length (ok : Small F k R pool) (a : Fin n) :
    ((coords m q).filter (active F k Y a)).length ≤ R := by
  by_cases hx : Y a ∈ pool
  · obtain ⟨_,s,few,yes⟩ := ok _ hx
    apply le_trans (length_filter ?_) few
    intro c on
    rcases Bool.or_eq_true_iff.mp on with h | h
    · obtain ⟨_,y,hy,req⟩ := localize inside h
      exact yes y hy c _ req
    obtain ⟨_,y,hy,req⟩ := localize inside h
    exact yes y hy c _ req
  apply le_trans (length_filter (s := ∅) ?_) (by simp)
  intro c on
  rcases Bool.or_eq_true_iff.mp on with h | h <;> exact (hx (localize inside h).1).elim

theorem opposed {a j : Fin n} (yes : edge F k (Y a) (Y j) = true) :
    ∃ c b, flag F k Y a b c = true ∧ flag F k Y j (!b) c = true := by
  obtain ⟨t,_,hit⟩ := List.any_eq_true.mp yes
  obtain ⟨d,h⟩ : ∃ d, demand F k d (Y a) (Y j) t = true :=
    (Bool.or_eq_true_iff.mp hit).elim (fun p ↦ ⟨false,p⟩) (fun p ↦ ⟨true,p⟩)
  exact ⟨t,d,flag_iff.mpr ⟨j,h⟩,flag_iff.mpr ⟨a,opposite.trans h⟩⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar
