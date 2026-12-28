module

public import Proofs.BeeKEM.Security.LiveGrowingMenuFamily
public import Proofs.BeeKEM.Security.IntervalRecovery

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery

open Live.Wave IdealSecret

variable {U Ω : Type} {P : Suite} {n : Nat} {a b : U} {xs : List U}

abbrev Watch := Nat → Bool

def observe (p : Nat) (watch : Watch) : Watch := fun j ↦ j == p+1 || watch j

def earlyView (j : Nat) : View := Finset.Ico 1 (j+1)

def warm (a : U) (watch : Watch) : Nat → List (Request U)
  | 0 => [.create a []]
  | l+1 => warm a watch l ++ [.update a] ++ if watch (l+1) then [.compromise a] else []

def warmLog (a : U) (watch : Watch) : Nat → List (Query U)
  | 0 => [.create a 0]
  | l+1 => warmLog a watch l ++ [.update a (l+1)] ++
      if watch (l+1) then [.compromise a (earlyView (l+1))] else []

variable [DecidableEq U] (I : Public.Inputs U P) (k : Nat) (a : U)

def solo (j : Nat) := rotate I (Public.Group.create a (I.initial a)) a j

theorem solo_leader (j : Nat) : Leader a [] (solo I a j) := by
  induction j with
  | zero => exact Leader.create _ _
  | succ j ih => exact (ih.rotateStep I).1

theorem solo_rank (j : Nat) : (solo I a j).rank = j+1 := by
  rw [solo, rotate.rank, Nat.add_comm]
  rfl

theorem solo_box (j : Nat) : (solo I a j).inbox a = earlyView j := by
  rw [solo, rotate.inbox]
  change ∅ ∪ Finset.Ico 1 (1+j) = Finset.Ico 1 (j+1)
  rw [Finset.empty_union, Nat.add_comm]

theorem solo_seen (j : Nat) : (solo I a j).seen = earlyView j :=
  ((solo_leader I a j).sync a List.mem_cons_self).symm.trans (solo_box I a j)

theorem solo_past (l j : Nat) (pos : 0 < j) (bound : j ≤ l) :
    (solo I a l).net.dag.past j = Finset.Ico 1 j := by
  have eq := rotate.past I (Public.Group.create a (I.initial a)) a (r := l)
    (show j-1 < l by omega)
  change (solo I a l).net.dag.past (1+(j-1)) = ∅ ∪ Finset.Ico 1 (1+(j-1)) at eq
  rwa [show 1+(j-1) = j by omega, Finset.empty_union] at eq

theorem warm_run (watch : Watch) (l : Nat) :
    Run I k (none, ∅) (warm a watch l) (some (solo I a l), ∅) (warmLog a watch l) := by
  induction l with
  | zero => exact ⟨rfl, rfl⟩
  | succ l ih =>
    have sent := update I k ∅ (solo_leader I a l).member
    rw [solo_rank] at sent
    have extra : Run I k (some (solo I a (l+1)), ∅)
        (if watch (l+1) then [.compromise a] else []) (some (solo I a (l+1)), ∅)
        (if watch (l+1) then [.compromise a (earlyView (l+1))] else []) := by
      split
      · exact ⟨rfl, by rw [← solo_box I a (l+1)]; rfl⟩
      · exact Run.nil _ _ _
    exact (ih.append sent).append extra

def target (p more : Nat) := p+4+more

def base (a b : U) (p : Nat) (watch : Watch) : List (Request U) :=
  warm a (observe p watch) (p+1) ++ added a b (p+3) [b] ++ sent a (p+4) [b]

def baseLog (a b : U) (p : Nat) (watch : Watch) : List (Query U) :=
  warmLog a (observe p watch) (p+1) ++ addedLog a b (p+2) [b] ++ sentLog a (p+3) [b]

def setup (a b : U) (p : Nat) (watch : Watch) : List U → List (Request U)
  | [] => base a b p watch
  | u :: us => setup a b p watch us ++ added a u (target p us.length + 1) (u :: b :: us)

def setupLog (a b : U) (p : Nat) (watch : Watch) : List U → List (Query U)
  | [] => baseLog a b p watch
  | u :: us => setupLog a b p watch us ++ addedLog a u (target p us.length) (u :: b :: us)

structure Prepared (a b : U) (xs : List U) (p : Nat) (g : Public.Group U P) : Prop
    extends Leader a (b :: xs) g where
  rank : g.rank = target p xs.length
  active : p+3 ∈ g.seen
  prior : g.net.dag.past (p+3) = Finset.Ico 1 (p+3)
  depth : (g.net.materialize (g.net.dag.past (p+3))).depth = 2
  early : ∀ j, 0 < j → j ≤ p+1 → g.net.dag.past j = Finset.Ico 1 j

variable {a} (p : Nat) (watch : Watch)

theorem prepare_base (ne : b ≠ a) :
    ∃ g, Run I k (none, ∅) (base a b p watch) (some g, ∅) (baseLog a b p watch) ∧
      Prepared a b [] p g := by
  let g := solo I a (p+1)
  have ready := solo_leader I a (p+1)
  have rank : g.rank = p+2 := solo_rank I a (p+1)
  obtain ⟨_, added, member, rfl⟩ := invite I k ready rank (x := b) (by simp [ne])
  let msg : Message U P := .add b (I.initial b)
  let d := posted g a msg [b]
  have id : d.rank = p+3 := (posted.rank g a msg [b]).trans (congrArg Nat.succ rank)
  obtain ⟨_, recovery, leader, rfl⟩ := send I k member id
  let change := Round.message I d a
  let z := posted d a change [b]
  have before : g.seen = Finset.Ico 1 (p+2) := solo_seen I a (p+1)
  have seen : d.seen = Finset.Ico 1 (p+3) := by
    rw [show d.seen = _ from posted.seen g a msg [b], before, rank,
      Nat.Ico_succ_right_eq_insert_Ico (show 1 ≤ p+2 by omega)]
  have run := ((warm_run I k a (observe p watch) (p+1)).append added).append recovery
  refine ⟨z, run, leader, (posted.rank d a change [b]).trans (congrArg Nat.succ id),
    ?_, ?_, ?_, ?_⟩
  · rw [show z.seen = _ from posted.seen d a change [b], id]
    exact Finset.mem_insert_self _ _
  · rw [show z.net = _ from posted.net d a change [b], ← id, member.past, id, seen]
  · rw [← id, posted.source d a change [b], member.height]
    exact (show Nat.clog 2 3 = 2 by decide)
  · intro j pos le
    have first : j ∈ g.seen := by rw [before]; exact Finset.mem_Ico.mpr ⟨pos, by omega⟩
    have next : j ∈ d.seen := by rw [seen]; exact Finset.mem_Ico.mpr ⟨pos, by omega⟩
    exact (posted.unchanged d a change [b] next).1.trans
      ((posted.unchanged g a msg [b] first).1.trans (solo_past I a (p+1) j pos le))

theorem prepare (good : (a :: b :: xs).Nodup) :
    ∃ g, Run I k (none, ∅) (setup a b p watch xs) (some g, ∅) (setupLog a b p watch xs) ∧
      Prepared a b xs p g := by
  induction xs with
  | nil =>
    exact prepare_base I k p watch (fun eq ↦ (List.nodup_cons.mp good).1 (by simp [eq]))
  | cons u us ih =>
    have previous : (a :: b :: us).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at good ⊢
      exact ⟨⟨good.1.1, good.1.2.2⟩, good.2.1.2, good.2.2.2⟩
    have out : u ∉ a :: b :: us := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at good ⊢
      exact ⟨Ne.symm good.1.2.1, Ne.symm good.2.1.1, good.2.2.1⟩
    obtain ⟨g, pre, ready⟩ := ih previous
    obtain ⟨d, step, next, rfl⟩ := invite I k ready.toLeader ready.rank out
    let add : Message U P := .add u (I.initial u)
    have earlier := posted.unchanged g a add (u :: b :: us) ready.active
    refine ⟨_, pre.append step, next.perm (List.Perm.swap _ _ _),
      (posted.rank g a _ _).trans (by rw [ready.rank]; rfl), ?_,
      earlier.1.trans ready.prior, ?_, ?_⟩
    · rw [posted.seen]
      exact Finset.mem_insert_of_mem ready.active
    · exact (congrArg Tree.depth earlier.2).trans ready.depth
    · intro j pos le
      have old : j ∈ g.net.dag.past (p+3) := by
        rw [ready.prior]
        exact Finset.mem_Ico.mpr ⟨pos, by omega⟩
      exact (posted.unchanged g a add (u :: b :: us) (g.closed _ ready.active old)).1.trans
        (ready.early j pos le)

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery
