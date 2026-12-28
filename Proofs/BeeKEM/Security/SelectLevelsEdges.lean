module

public import Proofs.BeeKEM.Security.SelectLevelsAccounting

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Accounting

variable {U : Type} {qs : List (Query U)} {j : Nat}

theorem two {u v : U} {c : Nat} {s : View}
    (ask : Query.challenge u c j ∈ qs) (leak : Query.compromise v s ∈ qs) :
    2 ≤ qs.countP readOnly := by
  rw [List.countP_eq_length_filter]
  have x : Query.challenge u c j ∈ qs.filter readOnly := List.mem_filter.mpr ⟨ask,rfl⟩
  have y : Query.compromise v s ∈ qs.filter readOnly := List.mem_filter.mpr ⟨leak,rfl⟩
  generalize qs.filter readOnly = l at *
  rcases l with _ | ⟨a,_|⟨b,t⟩⟩
  · contradiction
  · rw [List.mem_singleton] at x y
    cases x.trans y.symm
  simp only [List.length_cons]
  omega

theorem one {u : U} {c : Nat} (ask : Query.challenge u c j ∈ qs) :
    1 ≤ qs.countP readOnly := by
  rw [List.countP_eq_length_filter]
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨ask,rfl⟩)

end Accounting

namespace Profile

open Origin

theorem creator {u b : User m} {p : P.PK}
    (mem : (Tree.createGroup (P := P) u p).Member b) : b = u := by
  by_contra ne
  simp [Tree.Member,Tree.key,Tree.createGroup,ne] at mem

theorem alone_first {i : Slot q} {hh : 0 < h} {x : Draw P m q h}
    {v : BeeKEM.Sample (User m) P} (bound : Allocated hh x v) (first : i.val = 0) :
    Alone i v := by
  intro op mem same a τ sent b active
  have one := bound.bound.number mem
  rw [same,first] at one
  have empty : v.net.dag.past op = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j seen
    have pos := (bound.bound j (v.closed op mem seen)).1
    have lt := v.net.dag.ranked seen
    omega
  have author := (v.honest op mem).1
  rw [sent,Action.Enabled,empty,Network.start] at author
  rw [empty,Network.start] at active
  exact (creator active).trans (creator author).symm

end Profile

namespace Groups

variable {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} {k : Nat} {A : Derived.Tagged P n m q} {i : Slot q}
    {x : Draw P m q h} {y : Nat → Bits n}

local notation "tr" => transcript hh K e f k A x y

variable (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h)

include limit

theorem reads (hit : Screen.Accept k i.val (tr)) :
    i.val + 2 + (tr).log.countP Accounting.readOnly ≤ q+1 := by
  obtain ⟨mem,_⟩ := Lineage.update hh K e f k x y (fun _ ↦ false) _ i hit.2.2
  exact Accounting.derived _ k (x,y) (fun _ ↦ false) _ f (limit _) mem

theorem target_budget (hit : Screen.Accept k i.val (tr)) :
    i.val + 2 ≤ q := by
  obtain ⟨u,c,ask⟩ := hit.2.1
  have n := Accounting.one ask
  have total := reads limit hit
  omega

theorem leak_budget (hit : Screen.Accept k i.val (tr)) {u : User m} {s : View}
    (leak : Query.compromise u s ∈ (tr).log) :
    i.val + 3 ≤ q := by
  obtain ⟨v,c,ask⟩ := hit.2.1
  have n := Accounting.two ask leak
  have total := reads limit hit
  omega

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable {S : Sources P Unit}

include room

theorem first_row (first : i.val = 0) :
    (singleRow m h i).Covers hh K e f k A i S := by
  apply single_of_isolated limit room
  apply ae_of_all
  intro x y _
  exact Profile.alone_first (allocated_derived hh K e f k x y _ _ (limit _) room) first

theorem late_row (late : q ≤ i.val+2) :
    (prefixPlan m h i).Covers hh K e f k A i S := by
  apply prefix_of_received limit room
  apply ae_of_all
  intro x y t hit u s leak
  exact (Nat.not_succ_le_self _ ((leak_budget limit hit leak).trans late)).elim

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
