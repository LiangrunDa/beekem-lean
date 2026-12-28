module

public import Proofs.BeeKEM.Security.LiveGrowingRecoverRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery

open Live.Wave

variable {U Ω : Type} {P : Suite} {n k : Nat} [DecidableEq U] {a b : U}
    {g : Public.Group U P} {xs : List U} {pk old : P.PK}

def two (a b : U) (old pk : P.PK) : Tree U P :=
  .node (.node (.leaf a old) (.leaf b pk) []) (.node .empty .empty []) []

omit [DecidableEq U] in
theorem two.perfect (a b : U) (old pk : P.PK) : (two a b old pk (P := P)).Perfect :=
  ⟨⟨trivial, trivial, rfl⟩, ⟨trivial, trivial, rfl⟩, rfl⟩

theorem two.peers (a b : U) (old pk : P.PK) (τ : Tape P) (j : Nat)
    (lt : j < (two a b old pk (P := P)).depth) :
    layerPeers (two a b old pk) a τ j = [if j = 0 then pk else τ.dummy (j+1)] := by
  change j < 2 at lt
  interval_cases j <;>
    simp [layerPeers, siblingAt, two, Tree.key, Tree.depth, Tree.resolve, Version.targets]

theorem two.after {issued : Nat → P.PK → Prop} {path : Patch P}
    (hb : issued 0 pk) (src : PathLevels issued path) (len : path.layers.length = 2) :
    Levels issued ((two a b old pk).install a path) := by
  have down : path.down.layers.length = 1 := by simp [Patch.down, len]
  simp only [two, Tree.install, Tree.key, reduceCtorEq,
    ↓reduceIte]
  exact ⟨⟨src.1, hb, src.down.top down⟩, Levels.blank (by trivial) (by trivial), src.top len⟩

theorem leader_post {ys : List U} (h : Leader a xs g) (msg : Message U P) :
    let p := posted g a msg ys
    p.net.materialize p.seen = msg.apply (g.net.materialize g.seen) := by
  dsimp only
  rw [posted.net, posted.seen]
  exact h.post_view msg

variable (D : Data U Ω P n) (x : Ω)

def Source (a : U) (d : Nat) (p : P.PK) : Prop :=
  (∃ u, u ≠ a ∧ p = D.initial x u) ∨ p = (D.tape x a 3).key d

structure Repaired (a b : U) (g : Public.Group U P) : Prop where
  before : 1 ∈ g.net.dag.past 3
  shape : ∃ p, g.net.materialize (g.net.dag.past 3) = two a b p (D.initial x b)
  levels : Levels (Source D x a) (g.net.materialize g.seen)

theorem start (k : Nat) (ne : b ≠ a) :
    ∃ d, feed (D.publicInputs x) k (none, ∅) (beginAt a b) = (some d, ∅) ∧
      Repaired D x a b d := by
  let I := D.publicInputs x
  let g := Public.Group.create a (I.initial a)
  have create : Run I k (none, ∅) [.create a []] (some g, ∅) [.create a 0] := ⟨rfl, rfl⟩
  have initial : Leader a [] g := Leader.create _ _
  obtain ⟨_, one, first, rfl⟩ := send I k initial (show g.rank = 1 from rfl)
  let m := Round.message I g a
  let p := posted g a m []
  have pair : p.rank = 2 := posted.rank g a m []
  obtain ⟨_, inviteRun, joined, rfl⟩ := invite I k first pair (x := b) (by simp [ne])
  let add : Message U P := .add b (I.initial b)
  let d := posted p a add [b]
  have third : d.rank = 3 := (posted.rank p a add [b]).trans (congrArg Nat.succ pair)
  obtain ⟨_, last, _, rfl⟩ := send I k joined third
  let msg := Round.message I d a
  let z := posted d a msg [b]
  have old : g.net.materialize g.seen = Tree.createGroup a (I.initial a) :=
    Network.start _
  let pk := (I.patch a g.rank (g.tree a)).personal
  have after : d.net.materialize d.seen = two a b pk (D.initial x b) := by
    change (posted p a add [b]).net.materialize (posted p a add [b]).seen = _
    rw [leader_post first add]
    have update : p.net.materialize p.seen = m.apply (g.net.materialize g.seen) :=
      leader_post initial _
    rw [update, old]
    simp only [m, Round.message, Message.apply, Tree.install, Tree.createGroup, Tree.key,
      ↓reduceIte, reduceCtorEq]
    rfl
  have tree : d.tree a = two a b pk (D.initial x b) := joined.leader_view.trans after
  have oneMem : 1 ∈ d.seen := by
    rw [show d.seen = _ from posted.seen p a add [b],
      show p.seen = _ from posted.seen g a m []]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  refine ⟨z, (((create.append one).append inviteRun).append last).state, ?_, ⟨pk, ?_⟩, ?_⟩
  · have net : z.net = (d.publish a msg).net := posted.net _ _ _ _
    rw [net, ← third, joined.past]
    exact oneMem
  · rw [← third]
    exact (posted.source d a msg [b]).trans tree
  · have view : z.net.materialize z.seen = msg.apply (d.net.materialize d.seen) :=
      leader_post joined _
    rw [view, after]
    change Levels _ ((two a b pk (D.initial x b)).install a (I.patch a d.rank (d.tree a)))
    rw [tree, third]
    exact two.after (.inl ⟨b, ne, rfl⟩)
      (PathLevels.plan (two.perfect ..) (D.keys x) a (τ := D.tape x a 3)
        (fun _ _ ↦ .inr rfl)) (Tree.plan_length (two.perfect ..) a)

theorem advance {u : U} (h : Prepared a b xs g) (basic : Repaired D x a b g)
    (out : u ≠ a) :
    Repaired D x a b (posted g a (.add u (D.initial x u)) (u :: b :: xs)) := by
  let msg : Message U P := .add u (D.initial x u)
  have old := posted.unchanged g a msg (u :: b :: xs) h.three
  obtain ⟨pk, shape⟩ := basic.shape
  refine ⟨old.1.symm ▸ basic.before, ⟨pk, old.2.trans shape⟩, ?_⟩
  rw [leader_post h.toLeader]
  exact basic.levels.add u (.inl ⟨u, out, rfl⟩)

theorem prepared (k : Nat) (good : (a :: b :: xs).Nodup) :
    let I := D.publicInputs x
    ∃ g, Run I k (none, ∅) (Growing.setup a b xs) (some g, ∅) (setupLog a b xs) ∧
      Prepared a b xs g ∧ Repaired D x a b g := by
  intro I
  obtain ⟨g, trace, ready⟩ := prepare I k good
  refine ⟨g, trace, ready, ?_⟩
  clear ready
  induction xs generalizing g with
  | nil =>
    have ne : b ≠ a := fun eq ↦ (List.nodup_cons.mp good).1 (by simp [eq])
    obtain ⟨d, eq, basic⟩ := start D x k ne
    have same : g = d := Option.some.inj (congrArg Prod.fst (trace.state.symm.trans eq))
    exact same.symm ▸ basic
  | cons u us ih =>
    have previous : (a :: b :: us).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at good ⊢
      exact ⟨⟨good.1.1, good.1.2.2⟩, good.2.1.2, good.2.2.2⟩
    have out : u ∉ a :: b :: us := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at good ⊢
      exact ⟨Ne.symm good.1.2.1, Ne.symm good.2.1.1, good.2.2.1⟩
    obtain ⟨d, prev, ready⟩ := prepare I k previous
    obtain ⟨_, step, _, rfl⟩ := invite I k ready.toLeader ready.rank out
    have eq := congrArg Prod.fst (trace.state.symm.trans (prev.append step).state)
    rw [Option.some.inj eq]
    exact advance D x ready (ih previous d prev) (fun he ↦ out (by simp [he]))

end Proofs.BeeKEM.Security.Live.Growing.Recovery
