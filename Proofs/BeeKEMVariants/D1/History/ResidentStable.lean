module

public import Proofs.BeeKEMVariants.D1.History.LocalSharedFamily

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Resident

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

structure Resident (g : History U) (o : U) : Prop where
  start : 1 ∈ g.seen
  joined : g.event 1 = .join o
  never : Clean g g.seen o
  once : ∀ j ∈ g.seen, (g.event j).row = some o → j = 1

namespace Resident

variable (base : Resident g o)
include base

theorem publish (e : Event U) (same : e.row ≠ some o) (safe : Boundary.target e ≠ some o) :
    Resident (g.publish e) o := by
  have ext := g.publish_extends e
  refine ⟨ext.seen base.start,(ext.event _ base.start).trans base.joined,?_,?_⟩
  · rw [History.publish_seen]
    exact (base.never.later ext (Finset.Subset.refl _)).push (by rwa [History.publish_event])
  intro j mem eq
  rcases Finset.mem_insert.mp mem with rfl | old
  · rw [History.publish_event] at eq
    exact (same eq).elim
  rw [ext.event _ old] at eq
  exact base.once _ old eq

theorem receive (x : U) (i : ℕ) : Resident (g.receive x i) o :=
  ⟨base.start,base.joined,base.never,base.once⟩

omit [DecidableEq U] in
theorem quiet (le : g.Extends h) (same : h.seen = g.seen) : Resident h o := by
  refine ⟨le.seen base.start,(le.event _ base.start).trans base.joined,?_,?_⟩
  · rw [same]
    exact base.never.later le (Finset.Subset.refl _)
  intro j mem eq
  rw [same] at mem
  rw [le.event _ mem] at eq
  exact base.once _ mem eq

theorem maintain (route : Route o g h 0 n) : Resident h o := by
  have seen : ∀ {g h : History U} {i j : ℕ}, Route o g h i j → i = 0 → h.seen = g.seen := by
    intro g h i j path
    induction path with
    | nil | receive => exact fun _ ↦ rfl
    | publish => omega
    | trans _ _ l r =>
      intro zero
      exact (r (by omega)).trans (l (by omega))
  exact base.quiet route.later (seen route rfl)

theorem age (known : i ∈ g.seen) (live : In g (g.dag.atEvent i) o) :
    D1Recovery.age g i o = 0 := by
  obtain ⟨j,hit⟩ := active_rows live
  obtain ⟨hj,row⟩ := Finset.mem_filter.mp hit
  have jo := base.once j (g.dag.event_subset g.closed known hj) row
  have sub : rows g.event (g.inbox o) o ⊆ rows g.event (g.dag.atEvent i) o := by
    intro u hu
    obtain ⟨mem,hr⟩ := Finset.mem_filter.mp hu
    have eq : u = j := (base.once u (g.sub o mem) hr).trans jo.symm
    exact eq.symm ▸ hit
  rw [D1Recovery.age,Finset.sdiff_eq_empty_iff_subset.mpr sub,Finset.card_empty]

end Resident

theorem started (line : Main g o) (rank : g.rank = 2) : Resident g o := by
  have first (j) (mem : j ∈ g.seen) : j = 1 := by
    have := g.before mem
    have := g.positive _ mem
    omega
  obtain ⟨j,hj,join,_⟩ := TransportReview.after_drops (Roster.mem_members.mpr
    (line.inside o (Finset.mem_singleton_self _)))
  have h := g.sub _ hj
  have eq := first j h
  subst j
  refine ⟨h,join,?_,fun i hi _ ↦ first _ hi⟩
  intro i hi
  rw [first _ hi,join]
  nofun

end BeeKEMVariants.Dynamic.D1Resident
