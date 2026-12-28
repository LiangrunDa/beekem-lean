module

public import Proofs.BeeKEM.Security.LiveAdaptiveFollowing

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {Ω : Type} {n h : Nat} [DecidableEq U] {a b : U} {xs : List U}
    (D : Data U Ω P n) (f : Transform Ω n) (k p : Nat) (watch : Watch)
    (good : (a :: b :: xs).Nodup) (w : Nat → Bool) (x : Ω) (t : Nat → Bits n)

structure Mark (a b : U) (xs : List U) (k p : Nat) (watch : Watch) (ask : Bool)
    (tr : Transcript U) : Prop where
  first : Screen.Accept k (target p xs.length-1) tr
  next : ∃ tail, tr.log = setupLog a b p watch xs ++ (firstLog a b (target p xs.length) ask ++ tail)
  asked : ask = true → Screen.Accept k (target p xs.length) tr
  opened : ask = false → Query.reveal b 1 ∈ tr.log
  early : Query.compromise a (earlyView (p+1)) ∈ tr.log
  late : ∀ u ∈ a :: b :: xs, ∃ v, Query.compromise u v ∈ tr.log ∧
    ∀ y j, (y,j) ∈ (a :: b :: xs).zipIdx (target p xs.length) → j ∈ v

include good

theorem marked (test : U → Nat → Bits n → Bool)
    (turns : List (Response U P n) → Fin (h+1)) (pos : 0 < k) (le : ∀ hs, k ≤ (turns hs).val) :
    let s := following a test turns (fun _ ↦ true)
    let tr := (D.derived f).game.run (player a b xs p watch s) k w (x,t)
    ∃ tree, tree.depth = Nat.clog 2 (xs.length+3) ∧
      Mark a b xs k p watch
        (test b 1 (returned (output D f x) t w 0 a (target p xs.length) tree)) tr := by
  intro s tr
  let e := target p xs.length
  let us := a :: b :: xs
  let I := D.publicInputs x
  let out := output D f x
  have ne : b ≠ a := fun eq ↦ (List.nodup_cons.mp good).1 (by simp [eq])
  have path : Path a b xs p watch s tr := derived p watch D f k w (x,t) good s
  have left : (a, e) ∈ us.zipIdx e := List.mem_cons_self
  have start := path.scored left (by simp [s, following]) pos le (fun _ ↦ rfl)
  obtain ⟨g, d, ok, eq⟩ := derived_report D f k w x t p watch good s
  let tree := g.net.materialize g.seen
  let ask := test b 1 (returned out t w 0 a e tree)
  have depth := ok.prepared.toLeader.height
  rw [ok.prepared.toLeader.leader_view] at depth
  obtain ⟨⟨tail, prefixEq⟩, _⟩ :=
    following_report a test turns (fun _ ↦ true) I k out t w g d xs p watch ne
  have read : tr.log = setupLog a b p watch xs ++ (firstLog a b e ask ++ tail) :=
    (congrArg Transcript.log eq).trans prefixEq
  have issued : Query.update b (e+1) ∈ tr.log ∧ second b e ask ∈ tr.log := by
    rw [read]
    simp [firstLog]
  refine ⟨tree, depth, start, ⟨tail, read⟩, ?_, ?_, path.early.1, fun u hu ↦ path.late hu⟩
  · intro decision
    change ask = true at decision
    exact ⟨start.1, ⟨b, 1, by simpa only [second, decision, ↓reduceIte] using issued.2⟩,
      b, issued.1⟩
  · intro decision
    change ask = false at decision
    simpa only [second, decision, Bool.false_eq_true, ↓reduceIte] using issued.2

theorem marked_original (test : U → Nat → Bits n → Bool)
    (turns : List (Response U P n) → Fin (h+1)) (pos : 0 < k) (le : ∀ hs, k ≤ (turns hs).val) :
    let s := following a test turns (fun _ ↦ true)
    let tr := D.controller.source.game.run (player a b xs p watch s) k w (x,t)
    ∃ tree, tree.depth = Nat.clog 2 (xs.length+3) ∧
      Mark a b xs k p watch
        (test b 1 (returned (D.rootOutput x) t w 0 a (target p xs.length) tree)) tr := by
  rw [← D.original]
  exact marked D Data.unchanged k p watch good w x t test turns pos le

theorem both (E : Data U Ω P (n+1)) (outputMap : Transform Ω (n+1)) (pos : 0 < k) :
    let s : Decisions U P (n+1) k :=
      following a (fun _ _ value ↦ value 0) (fun _ ↦ Fin.last k) (fun _ ↦ true)
    let A := player a b xs p watch s
    ∀ bit : Bool, Mark a b xs k p watch bit
      ((E.derived outputMap).game.run A k (fun _ ↦ false) (x, fun _ _ ↦ bit)) := by
  intro _ _ bit
  obtain ⟨_, _, branch⟩ := marked E outputMap k p watch good (fun _ ↦ false) x
    (fun _ _ ↦ bit) (fun _ _ value ↦ value 0) (fun _ ↦ Fin.last k) pos (fun _ ↦ le_rfl)
  exact branch

theorem both_original (E : Data U Ω P (n+1)) (pos : 0 < k) :
    let s : Decisions U P (n+1) k :=
      following a (fun _ _ value ↦ value 0) (fun _ ↦ Fin.last k) (fun _ ↦ true)
    let A := player a b xs p watch s
    ∀ bit : Bool, Mark a b xs k p watch bit
      (E.controller.source.game.run A k (fun _ ↦ false) (x, fun _ _ ↦ bit)) := by
  rw [← E.original]
  exact both k p watch good x E Data.unchanged pos

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive
