module

public import Proofs.BeeKEM.Security.SelectLevelsCapacityAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Links

variable {E : Evidence m q h} {a b : Address m q h} {r : Nat}

def requests (E : Evidence m q h) : Address m q h → List (Finset (Address m q h))
  | .inr (.inr (i,l)) => ((E.inputs i).take l.val).flatten
  | _ => []

def children (E : Evidence m q h) (a : Address m q h) :=
  ((requests E a).toFinset.biUnion id).filter fun b ↦ rank b < rank a

theorem mem_requests {s : Finset (Address m q h)} :
    s ∈ requests E a ↔ demand E a s := by
  rcases a with _|_|⟨i,l⟩
  · simp [requests,demand]
  · simp [requests,demand]
  rw [requests,List.mem_flatten,demand]
  constructor
  · rintro ⟨ps,inList,mem⟩
    obtain ⟨d,get⟩ := List.mem_iff_getElem?.mp inList
    have small := (List.getElem?_eq_some_iff.mp get).choose
    rw [List.length_take] at small
    have lt := (lt_min_iff.mp small).1
    rw [List.getElem?_take_of_lt lt] at get
    exact ⟨_,lt,_,get,mem⟩
  rintro ⟨d,lt,ps,get,mem⟩
  exact ⟨ps,List.mem_iff_getElem?.mpr ⟨d,by rw [List.getElem?_take_of_lt lt,get]⟩,mem⟩

theorem mem_children : b ∈ children E a ↔ edge false E a b := by
  simp only [children,mem_filter,mem_biUnion,List.mem_toFinset,mem_requests,id_eq,
    edge,Links.prior,Bool.false_eq_true,false_implies,and_true]
  exact and_comm

def scan (E : Evidence m q h) (a : Address m q h) : Nat → Finset (Address m q h)
  | 0 => {a}
  | n+1 =>
    let reached := scan E a n
    reached ∪ reached.biUnion (children E)

abbrev Route (E : Evidence m q h) :=
  Relation.ReflTransGen (edge false E)

theorem step : b ∈ scan E a (r+1) ↔
    b ∈ scan E a r ∨ ∃ c ∈ scan E a r, edge false E c b := by
  simp only [scan,mem_union,mem_biUnion,mem_children]

theorem scan_mono {l : Nat} (le : r ≤ l) : scan E a r ⊆ scan E a l := by
  induction le with
  | refl => exact Subset.rfl
  | step _ ih => exact fun _ mem ↦ step.mpr (.inl (ih mem))

theorem route_of_mem (mem : b ∈ scan E a r) : Route E a b := by
  induction r generalizing b with
  | zero => rw [scan,mem_singleton] at mem; subst b; exact .refl
  | succ n ih =>
    rcases step.mp mem with old|⟨c,yes,link⟩
    · exact ih old
    exact (ih yes).tail link

theorem mem_of_route (path : Route E a b) (enough : rank a ≤ r + rank b) :
    b ∈ scan E a r := by
  induction path generalizing r with
  | refl => exact scan_mono (Nat.zero_le r) (by simp [scan])
  | @tail c b prev link ih =>
    have lt : rank b < rank c := link.1
    have ge : rank c ≤ rank a := by
      clear enough lt link ih
      induction prev with
      | refl => exact le_rfl
      | tail _ e h => exact le_trans (Nat.le_of_lt e.1) h
    cases r with
    | zero => omega
    | succ r => exact step.mpr (.inr ⟨c,ih (by omega),link⟩)

def closure (E : Evidence m q h) (a : Address m q h) := scan E a (rank a)

theorem mem_closure : b ∈ closure E a ↔ Route E a b :=
  ⟨route_of_mem,fun path ↦ mem_of_route path (Nat.le_add_right ..)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
