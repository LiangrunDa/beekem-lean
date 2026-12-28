module

public import Proofs.BeeKEM.Security.LiveGrowingRotate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing

open Wave

variable {U : Type} {P : Suite}

def close (a b : U) : List (Request U) := [.compromise a, .compromise b]

def requests (a b : U) (xs : List U) (r : Nat) :=
  firstPhase a b xs ++ steps a r ++ steps b r ++ close a b

def log (a b : U) (xs : List U) (r : Nat) (sa sb : View) : List (Query U) :=
  firstLog a b xs ++ turns a (xs.length+6) r ++ turns b (xs.length+6+r) r ++
    [.compromise a sa, .compromise b sb]

structure Window (dag : DAG) (initial s : View) (d r : Nat) : Prop where
  view : s = initial ∪ Finset.Ico d (d+r)
  past : ∀ j < r, dag.past (d+j) = initial ∪ Finset.Ico d (d+j)

variable [DecidableEq U] (I : Public.Inputs U P) (a b : U) (g : Public.Group U P) (r : Nat)

def finish := rotate I (rotate I g a r) b r

namespace finish

theorem seen : g.seen ⊆ (finish I a b g r).seen :=
  (rotate.seen I g a r).trans (rotate.seen I _ b r)

theorem old : Unchanged g.net (finish I a b g r).net g.seen := by
  have first := rotate.old I g a r
  have second := rotate.old I (rotate I g a r) b r
  have incl := rotate.seen I g a r
  exact ⟨second.creator.trans first.creator, second.initial.trans first.initial,
    fun e he ↦ (second.past _ (incl he)).trans (first.past _ he),
    fun e he ↦ (second.msg _ (incl he)).trans (first.msg _ he)⟩

theorem earlier {i : Nat} (mem : i ∈ g.seen) :
    let d := finish I a b g r
    d.net.materialize (d.net.dag.past i) = g.net.materialize (g.net.dag.past i) :=
  (rotate.earlier I _ b r (rotate.seen I g a r mem)).trans (rotate.earlier I g a r mem)

variable {a b g} {xs : List U} {v : View} (h : Joined a b xs v (xs.length+4) g)

include h

theorem aWindow : Window (finish I a b g r).net.dag g.seen ((finish I a b g r).inbox a)
    (xs.length+6) r := by
  have ne : a ≠ b := fun eq ↦ (List.nodup_cons.mp h.distinct).1 (by simp [eq])
  have eq : g.rank = xs.length+6 := h.next
  rw [← eq]
  refine ⟨?_, fun j lt ↦ ?_⟩
  · rw [finish, rotate.other _ _ _ _ ne, rotate.inbox, h.sync a List.mem_cons_self]
  · have left := rotate.past I g a lt
    rw [h.sync a List.mem_cons_self] at left
    exact ((rotate.old I _ b r).past _ (rotate.issued I g a lt)).trans left

theorem bWindow : Window (finish I a b g r).net.dag g.seen ((finish I a b g r).inbox b)
    (xs.length+6+r) r := by
  have ne : b ≠ a := fun eq ↦ (List.nodup_cons.mp h.distinct).1 (by simp [eq])
  have eq : (rotate I g a r).rank = xs.length+6+r :=
    (rotate.rank I g a r).trans (congrArg (· + r) h.next)
  have initial : (rotate I g a r).inbox b = g.seen :=
    (rotate.other I g a r ne).trans (h.sync b (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [← eq, finish, rotate.inbox, initial]
  refine ⟨rfl, fun j lt ↦ ?_⟩
  rw [rotate.past I _ b lt, initial]

theorem concurrent :
    Concurrent (finish I a b g r).net.dag (xs.length+4) (xs.length+5) := by
  have kept := old I a b g r
  rw [Concurrent, kept.past _ h.firstMem, kept.past _ h.secondMem]
  exact h.toParallel.concurrent

theorem twoHeights : TwoHeights (finish I a b g r) := by
  exact ⟨seen I a b g r h.one, seen I a b g r h.three,
    (congrArg Tree.depth (earlier I a b g r h.one)).trans h.first,
    (congrArg Tree.depth (earlier I a b g r h.three)).trans h.second⟩

theorem laterHeights :
    let N := (finish I a b g r).net
    (N.materialize (N.dag.past (xs.length+4))).depth = Nat.clog 2 (xs.length+3) ∧
    (N.materialize (N.dag.past (xs.length+5))).depth = Nat.clog 2 (xs.length+3) :=
  ⟨(congrArg Tree.depth (earlier I a b g r h.firstMem)).trans h.toParallel.height.1,
    (congrArg Tree.depth (earlier I a b g r h.secondMem)).trans h.toParallel.height.2⟩

end finish

variable {a b g r} {xs : List U} {v : View}

theorem endgame (k r : Nat) (h : Joined a b xs v (xs.length+4) g)
    (start : Run I k (none, ∅) (firstPhase a b xs)
      (some g, used a b (xs.length+4)) (firstLog a b xs)) :
    let d := finish I a b g r
    Run I k (none, ∅) (requests a b xs r) (some d, used a b (xs.length+4))
      (log a b xs r (d.inbox a) (d.inbox b)) := by
  let us := used a b (xs.length+4)
  have ha : a ∈ a :: b :: xs := List.mem_cons_self
  have hb : b ∈ a :: b :: xs := List.mem_cons_of_mem _ List.mem_cons_self
  have left := rotate.run I k us h.toFixed ha r
  have right := rotate.run I k us (rotate.fixed I h.toFixed ha r) hb r
  rw [h.next] at left
  rw [rotate.rank, h.next] at right
  let d := finish I a b g r
  have last : Run I k (some d, us) (close a b) (some d, us)
      [.compromise a (d.inbox a), .compromise b (d.inbox b)] := ⟨rfl, rfl⟩
  exact ((start.append left).append right).append last

theorem run (k r : Nat) (good : (a :: b :: xs).Nodup) :
    ∃ v g, Joined a b xs v (xs.length+4) g ∧
    let d := finish I a b g r
    Run I k (none, ∅) (requests a b xs r) (some d, used a b (xs.length+4))
      (log a b xs r (d.inbox a) (d.inbox b)) := by
  obtain ⟨v, g, prefixRun, joined⟩ := first I k good
  exact ⟨v, g, joined, endgame I k r joined prefixRun⟩

namespace Window

variable {dag : DAG} {initial s : View} {d k : Nat} {u : U} {qs : List (Query U)}
    (window : Window dag initial s d r)
    (present : ∀ j < r, Query.update u (d+j) ∈ qs)

include window present

omit [DecidableEq U] in
theorem latest (pos : 0 < r) (o : Nat) :
    o ∈ ctou dag qs s ↔ o = d + (r-1) := by
  let e := d + (r-1)
  have last : e ∈ s := by
    rw [window.view]
    exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)
  have fresh : IsUpdate qs e := ⟨u, present _ (by omega)⟩
  have before (h : Nat) (hh : h ∈ s) (ne : h ≠ e) : h ∈ dag.past e := by
    rw [window.view, Finset.mem_union, Finset.mem_Ico] at hh
    rw [window.past _ (show r-1 < r by omega), Finset.mem_union, Finset.mem_Ico]
    exact hh.imp_right fun _ ↦ by omega
  constructor
  · rintro ⟨h, head, hit⟩
    have eq : h = e := by_contra fun ne ↦ head.2 e last (before h head.1 ne)
    subst h
    exact (latestAt_update last fresh).mp hit
  · rintro rfl
    apply head_update_mem _ fresh
    refine ⟨last, fun h hh early ↦ ?_⟩
    apply dag.not_past e
    by_cases eq : h = e
    · exact eq ▸ early
    · exact dag.trans (before h hh eq) early

omit [DecidableEq U] in
theorem forward (pos : 0 < k) (le : k ≤ r) {c o : Nat} (hc : c ∈ initial)
    (ho : o ∈ ctou dag qs s) : FSU dag k qs c u o := by
  refine ⟨pos, fun i ↦ d + (r-k+i.val),
    ⟨fun i ↦ present _ (by omega), ?_⟩, ?_, ?_⟩
  · intro i j lt
    rw [window.past _ (show r-k+j.val < r by omega)]
    exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)
  · rw [window.past _ (show r-k+0 < r by omega)]
    exact Finset.mem_union_left _ hc
  · rw [(window.latest present (by omega) o).mp ho]
    dsimp only
    rw [show r-k+(k-1) = r-1 by omega]
    exact Finset.mem_insert_self _ _

end Window

end Proofs.BeeKEM.Security.Live.Growing
