module

public import Proofs.BeeKEMVariants.D1.History.LocalReadySteps

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalReady

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open BeeKEMVariants.Dynamic.TransportReview

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

abbrev In (g : History U) (K : View) (x : U) := Active g.dag g.event K x

def Clean (g : History U) (K : View) (x : U) : Prop :=
  ∀ i ∈ K, Boundary.target (g.event i) ≠ some x

theorem Clean.empty (c : Clean g K x) : Threshold.removals g.event K x = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨mem,drop⟩ := Finset.mem_filter.mp hi
  exact c _ mem drop

omit [DecidableEq U] in
theorem Clean.later (c : Clean g K x) (le : g.Extends h) (sub : K ⊆ g.seen) :
    Clean h K x := fun i hi ↦ by rw [le.event _ (sub hi)]; exact c i hi

omit [DecidableEq U] in
theorem Clean.shrink (c : Clean g K x) (sub : F ⊆ K) : Clean g F x :=
  fun _ hi ↦ c _ (sub hi)

omit [DecidableEq U] in
theorem Clean.push (c : Clean g K x) (now : Boundary.target (g.event i) ≠ some x) :
    Clean g (insert i K) x := by
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | old
  · exact now
  exact c _ old

structure LiveSet (g : History U) (K : View) (R : Finset U) : Prop where
  sub : K ⊆ g.seen
  closed : g.dag.Closed K
  inside : ∀ x ∈ R, In g K x
  clean : ∀ x ∈ R, Clean g K x

structure Scene (g : History U) (K : View) (R : Finset U) : Prop extends LiveSet g K R where
  only : ∀ x, In g K x → x ∈ R

omit [DecidableEq U] in
theorem LiveSet.later (base : LiveSet g K R) (le : g.Extends h) : LiveSet h K R := by
  refine ⟨base.sub.trans le.seen,?_,fun x hx ↦ (le.active base.sub).mpr (base.inside x hx),
    fun x hx ↦ (base.clean x hx).later le base.sub⟩
  intro i hi
  rw [le.past _ (base.sub hi)]
  exact base.closed i hi

omit [DecidableEq U] in
theorem Scene.later (base : Scene g K R) (le : g.Extends h) : Scene h K R :=
  ⟨base.toLiveSet.later le,fun x hx ↦ base.only x ((le.active base.sub).mp hx)⟩

omit [DecidableEq U] in
theorem Scene.iff (base : Scene g K R) : In g K x ↔ x ∈ R :=
  ⟨base.only x,base.inside x⟩

theorem Scene.members (base : Scene g K R) : Roster.members g K = R := by
  ext x
  exact Roster.mem_members.trans base.iff

structure Stock (g : History U) (K : View) (u : Fin w ↪ ℕ) : Prop where
  known : ∀ j, u j ∈ g.seen
  old : ∀ j, ∃ x, g.event (u j) = .update x
  free : ∀ j, u j ∉ K
  full : ∀ j, g.dag.past (u j) ⊆ K

omit [DecidableEq U] in
theorem Stock.later (stock : Stock g K u) (le : g.Extends h) : Stock h K u := by
  refine ⟨fun j ↦ le.seen (stock.known j),?_,stock.free,?_⟩
  · intro j
    rw [le.event _ (stock.known j)]
    exact stock.old j
  intro j
  rw [le.past _ (stock.known j)]
  exact stock.full j

omit [DecidableEq U] in
theorem Stock.independent (stock : Stock g K u) (i j : Fin w) :
    u i ∉ g.dag.past (u j) := fun bad ↦ stock.free i (stock.full j bad)

theorem LiveSet.rotate (base : LiveSet g K R) (known : i ∈ g.seen) (fresh : i ∉ K)
    (sub : g.dag.past i ⊆ K) (rot : g.event i = .update y) :
    LiveSet g (insert i K) R := by
  refine ⟨Finset.insert_subset known base.sub,?_,?_,?_⟩
  · intro j hj
    apply Finset.Subset.trans _ (Finset.subset_insert _ _)
    rcases Finset.mem_insert.mp hj with rfl | old
    · exact sub
    exact base.closed _ old
  · intro x hx
    rw [In,Threshold.update_iff base.closed fresh sub rot]
    exact ⟨base.inside _ hx,(Threshold.tau_zero.mpr (base.clean _ hx).empty).le.trans
      (Nat.zero_le _)⟩
  exact fun _ hx ↦ (base.clean _ hx).push (by rw [rot]; nofun)

theorem Scene.rotate (base : Scene g K R) (known : i ∈ g.seen) (fresh : i ∉ K)
    (sub : g.dag.past i ⊆ K) (rot : g.event i = .update y) : Scene g (insert i K) R :=
  ⟨base.toLiveSet.rotate known fresh sub rot,fun _ hit ↦ base.only _
    ((Threshold.update_iff base.closed fresh sub rot).mp hit).1⟩

omit [DecidableEq U] in
theorem Stock.not_chosen (stock : Stock g K u) {j : Fin w} {X : Finset (Fin w)}
    (miss : j ∉ X) : u j ∉ K ∪ X.map u := by
  rw [Finset.mem_union,Finset.mem_map' u]
  exact fun h ↦ h.elim (stock.free j) miss

theorem LiveSet.select (base : LiveSet g K R) (stock : Stock g K u) (X : Finset (Fin w)) :
    LiveSet g (K ∪ X.map u) R := by
  induction X using Finset.induction_on with
  | empty => simpa using base
  | @insert j X fresh ih =>
    obtain ⟨y,rot⟩ := stock.old j
    rw [Finset.map_insert,Finset.union_insert]
    exact ih.rotate (stock.known j) (stock.not_chosen fresh)
      ((stock.full j).trans Finset.subset_union_left) rot

theorem Scene.select (base : Scene g K R) (stock : Stock g K u) (X : Finset (Fin w)) :
    Scene g (K ∪ X.map u) R := by
  induction X using Finset.induction_on with
  | empty => simpa using base
  | @insert j X fresh ih =>
    obtain ⟨y,rot⟩ := stock.old j
    rw [Finset.map_insert,Finset.union_insert]
    exact ih.rotate (stock.known j) (stock.not_chosen fresh)
      ((stock.full j).trans Finset.subset_union_left) rot

end BeeKEMVariants.Dynamic.D1LocalReady
