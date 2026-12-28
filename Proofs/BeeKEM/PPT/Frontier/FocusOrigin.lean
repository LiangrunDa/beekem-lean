module

public import Proofs.BeeKEM.PPT.Frontier.FocusFilter
public import Proofs.BeeKEM.Security.PhaseForgetScan
public import Proofs.BeeKEM.Security.ResidualSupport

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Phase.Learning
open Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open scoped ENNReal

namespace Focus

section Projection

variable {M Q : Nat} {x y : Transcript (User M)}

def just (M : Nat) (i : Wide.Slot Q) : Mask M Q :=
  ⟨fun _ ↦ false,fun j ↦ decide (j = i)⟩

theorem independent_iff (x : Transcript (User M)) (i : Wide.Slot Q) :
    Independent x i ↔ (just M i).Rostered x.dag x.log := by
  constructor
  · intro ok j mark
    obtain rfl := of_decide_eq_true (show decide (j = i) = true from mark)
    exact ⟨fun a e ↦ (ok.1 a e).elim, fun b e ↦ (ok.2 b e).elim⟩
  intro reg
  obtain ⟨init,rows⟩ := reg i (by simp [just])
  refine ⟨fun a h ↦ Bool.false_ne_true (init a h),fun j h ↦ ?_⟩
  exact h.lt.ne (of_decide_eq_true (rows j h))

theorem Pending.original (dag : y.dag = x.dag) (log : List.Forall₂ Phase.Weakens x.log y.log)
    (bad : Pending Q y) : Pending Q x := by
  obtain ⟨pos,len,⟨a,l,snap⟩,i,⟨⟨u,c,on,ask⟩,v,up⟩,dep,e,old,b,d,add⟩ := bad
  have edits := Phase.changes log
  refine ⟨pos,log.length_eq.symm ▸ len,⟨a,l,edits.exposed.mp snap⟩,
    i,⟨⟨u,c,on,edits.original ask⟩,v,edits.update.mp up⟩,?_,e,dag ▸ old,b,d,edits.added.mp add⟩
  intro free
  apply dep
  rw [independent_iff, ← Scan.rostered_iff, dag, ← Phase.rostered log,
    Scan.rostered_iff, ← independent_iff]
  exact free

end Projection

section Local

variable {P : Suite} {n m q h N : Nat}
    (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q) (k : Nat)
    (J : Phase.Partition (q+1) N)
    (v : Phase.Seed n N (q+1))
    (ω : Coins (Draw P m q h) (Bits n)) (b : Bool)

theorem origin :
    let t := Joint.run k G f (fun ids ↦ Phase.stage J k v (A ids)) ω b
    Game.Accept k true t → Pending q t →
    ∃ y, let u := Joint.run k G f A (ω.1,y) false
         Game.Accept k true u ∧ Pending q u := by
  intro t hit bad
  let i := (Phase.ticket n N (q+1) v).1
  let p := Phase.truncate ((J.ord i).trans (J.le i)) (Phase.ticket n N (q+1) v).2
  have cap := Phase.game_capture G f (A (Derived.tags ω.1)) k p b (J.ord i) ω
  let w := Phase.switch (Phase.boundary (J.left i) (J.right i) b)
  let u := Phase.attach p ω
  obtain ⟨y,eq⟩ := Residual.realized G f (fun x ↦ A (Derived.tags x)) k u.1 u.2 w
  have rel : Public.visible ((G.derived f).game.run (A (Derived.tags ω.1)) k w u) =
      Joint.run k G f A (ω.1,y) false := eq
  refine ⟨y,?_⟩
  rw [← rel]
  exact ⟨cap.score.mp hit,bad.original cap.1
    (cap.2.1.symm ▸ Phase.window_weakens (J.left i) (J.right i) _)⟩

end Local

end Focus

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
