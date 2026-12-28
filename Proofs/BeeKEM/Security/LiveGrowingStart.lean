module

public import Proofs.BeeKEM.Security.LiveGrowingLeader

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing

open Wave

variable {U : Type} {P : Suite} {a b x : U} {xs : List U} {e : Nat}

def sent (a : U) (c : Nat) (xs : List U) : List (Request U) := .update a :: sendTo a c xs

def added (a x : U) (c : Nat) (xs : List U) : List (Request U) := .add a x :: sendTo a c xs

def sentLog (a : U) (e : Nat) (xs : List U) : List (Query U) :=
  .update a e :: deliveries a (e+1) xs

def addedLog (a x : U) (e : Nat) (xs : List U) : List (Query U) :=
  .add a x e :: deliveries a (e+1) xs

variable [DecidableEq U] (I : Public.Inputs U P) (k : Nat) {g : Public.Group U P}

theorem send (h : Leader a xs g) (id : g.rank = e) :
    ∃ d, Run I k (some g, ∅) (sent a (e+1) xs) (some d, ∅) (sentLog a e xs) ∧
      Leader a xs d ∧ d = posted g a (Round.message I g a) xs := by
  subst e
  obtain ⟨post, ready⟩ := h.rotateStep I
  refine ⟨_, ?_, post, rfl⟩
  have idx : (Round.post I g a).index a (g.rank + 1) = some g.rank := by
    simpa only [Round.post, h.count] using g.index_new a (Round.message I g a)
  have done := spread.run I k ∅ (g := Round.post I g a)
    (show g.rank ∈ (Round.post I g a).seen from Finset.mem_insert_self _ _) idx
    (List.nodup_cons.mp h.distinct).2 ready
  exact (update I k ∅ h.member).append done

theorem invite (h : Leader a xs g) (id : g.rank = e) (out : x ∉ a :: xs) :
    ∃ d, Run I k (some g, ∅) (added a x (e+1) (x :: xs)) (some d, ∅)
      (addedLog a x e (x :: xs)) ∧
      Leader a (x :: xs) d ∧ d = posted g a (.add x (I.initial x)) (x :: xs) := by
  subst e
  obtain ⟨post, ready⟩ := h.inviteStep (I.initial x) out
  refine ⟨_, ?_, post, rfl⟩
  let msg : Message U P := .add x (I.initial x)
  have idx : (g.publish a msg).index a (g.rank + 1) = some g.rank := by
    simpa only [h.count] using g.index_new a msg
  have done := spread.run I k ∅ (g := g.publish a msg)
    (show g.rank ∈ (g.publish a msg).seen from Finset.mem_insert_self _ _) idx
    (List.nodup_cons.mp post.distinct).2 ready
  have yes : (((g.tree a).key a).isSome && ((g.tree a).key x).isNone) = true := by
    rw [Option.isSome_iff_exists.mpr h.member, h.leader_view, h.missing out]
    rfl
  apply Run.cons _ _ done <;>
    simp only [Public.Inputs.plain, Public.Inputs.process, yes, ↓reduceIte] <;> rfl

structure TwoHeights (g : Public.Group U P) : Prop where
  one : 1 ∈ g.seen
  three : 3 ∈ g.seen
  first : (g.net.materialize (g.net.dag.past 1)).depth = 1
  second : (g.net.materialize (g.net.dag.past 3)).depth = 2

theorem TwoHeights.keep (h : TwoHeights g) (a : U) (msg : Message U P) (xs : List U) :
    TwoHeights (posted g a msg xs) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [posted.seen]
    exact Finset.mem_insert_of_mem h.one
  · rw [posted.seen]
    exact Finset.mem_insert_of_mem h.three
  · rw [(posted.unchanged g a msg xs h.one).2, h.first]
  · rw [(posted.unchanged g a msg xs h.three).2, h.second]

def beginAt (a b : U) : List (Request U) :=
  [.create a []] ++ sent a 2 [] ++ added a b 3 [b] ++ sent a 4 [b]

def beginLog (a b : U) : List (Query U) :=
  [.create a 0] ++ sentLog a 1 [] ++ addedLog a b 2 [b] ++ sentLog a 3 [b]

theorem initial (ne : b ≠ a) :
    ∃ d, Run I k (none, ∅) (beginAt a b) (some d, ∅) (beginLog a b) ∧
      Leader a [b] d ∧ d.rank = 4 ∧ TwoHeights d := by
  let g := Public.Group.create a (I.initial a)
  have create : Run I k (none, ∅) [.create a []] (some g, ∅) [.create a 0] := ⟨rfl, rfl⟩
  have start : Leader a [] g := Leader.create _ _
  have base : g.rank = 1 := rfl
  obtain ⟨p, first, after, rfl⟩ := send I k start base
  let m := Round.message I g a
  let p := posted g a m []
  have pair : p.rank = 2 := posted.rank g a m []
  obtain ⟨d, second, joined, rfl⟩ := invite I k after pair (x := b) (by simp [ne])
  let add : Message U P := .add b (I.initial b)
  let d := posted p a add [b]
  have third : d.rank = 3 := (posted.rank p a add [b]).trans (congrArg Nat.succ pair)
  obtain ⟨_, last, finish, rfl⟩ := send I k joined third
  refine ⟨_, ((create.append first).append second).append last, finish, ?_, ?_⟩
  · exact (posted.rank d a _ [b]).trans (congrArg Nat.succ third)
  · let m' := Round.message I d a
    have one : 1 ∈ p.seen := by
      rw [show p.seen = _ from posted.seen g a m []]
      exact Finset.mem_insert_self _ _
    have old : 1 ∈ d.seen := by
      rw [show d.seen = _ from posted.seen p a add [b]]
      exact Finset.mem_insert_of_mem one
    change TwoHeights (posted d a m' [b])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [posted.seen]
      exact Finset.mem_insert_of_mem old
    · rw [posted.seen, third]
      exact Finset.mem_insert_self _ _
    · rw [(posted.unchanged d a m' [b] old).2, (posted.unchanged p a add [b] one).2]
      have depth := congrArg Tree.depth (posted.source g a m [])
      exact depth.trans (start.height.trans (show Nat.clog 2 2 = 1 by decide))
    · rw [← third, (posted.source d a m' [b])]
      exact joined.height.trans (show Nat.clog 2 3 = 2 by decide)

def setup (a b : U) : List U → List (Request U)
  | [] => beginAt a b
  | y :: ys => setup a b ys ++ added a y (ys.length+5) (y :: b :: ys)

def setupLog (a b : U) : List U → List (Query U)
  | [] => beginLog a b
  | y :: ys => setupLog a b ys ++ addedLog a y (ys.length+4) (y :: b :: ys)

theorem Leader.perm {ys : List U} (h : Leader a xs g) (perm : xs.Perm ys) : Leader a ys g := by
  have eq := perm.cons a
  refine ⟨eq.nodup_iff.mp h.distinct, h.count, h.others, ?_, ?_, ?_, ?_⟩
  · rw [h.size, perm.length_eq]
  · exact fun u ↦ (h.members u).trans eq.mem_iff
  · exact fun _ out ↦ h.absent _ (mt eq.mem_iff.mp out)
  · exact fun _ hy ↦ h.sync _ (eq.mem_iff.mpr hy)

structure Prepared (a b : U) (xs : List U) (g : Public.Group U P) : Prop
    extends Leader a (b :: xs) g, TwoHeights g where
  rank : g.rank = xs.length + 4

theorem prepare (good : (a :: b :: xs).Nodup) :
    ∃ d, Run I k (none, ∅) (setup a b xs) (some d, ∅) (setupLog a b xs) ∧ Prepared a b xs d := by
  induction xs with
  | nil =>
    have ne : b ≠ a := fun eq ↦ (List.nodup_cons.mp good).1 (by simp [eq])
    obtain ⟨g, step, lead, size, heights⟩ := initial I k ne
    exact ⟨g, step, lead, heights, size⟩
  | cons x xs ih =>
    have previous : (a :: b :: xs).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at good ⊢
      exact ⟨⟨good.1.1, good.1.2.2⟩, good.2.1.2, good.2.2.2⟩
    have out : x ∉ a :: b :: xs := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at good ⊢
      exact ⟨Ne.symm good.1.2.1, Ne.symm good.2.1.1, good.2.2.1⟩
    obtain ⟨g, pre, ready⟩ := ih previous
    obtain ⟨d, step, next, rfl⟩ := invite I k ready.toLeader ready.rank out
    exact ⟨_, pre.append step, next.perm (List.Perm.swap _ _ _), ready.toTwoHeights.keep _ _ _,
      (posted.rank g a _ _).trans (by rw [ready.rank, List.length_cons])⟩

end Proofs.BeeKEM.Security.Live.Growing
