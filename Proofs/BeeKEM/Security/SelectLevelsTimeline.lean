module

public import Proofs.BeeKEM.Security.SelectLevelsEdges

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Timeline

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Phase.Private.Single
open Common.Pack
open Agreement.Observe (nodes)

variable {j e c : Nat}

def Budget (s : Syntax.State (User m)) (j : Nat) :=
  s = none ∨ (0 < j ∧ Target.Sizes s (j-1))

theorem step {s : Syntax.State (User m)} (ok : Budget s j) (r : Request (User m)) :
    Budget (Syntax.step s r).state (j+1) := by
  right
  refine ⟨Nat.succ_pos _,?_⟩
  rcases ok with rfl|⟨pos,old⟩
  · have empty : nodes (Syntax.step none r).state = ∅ := by
      cases r with
      | create _ xs => cases xs <;> rfl
      | _ => rfl
    exact ⟨by rw [empty,Finset.card_empty]; omega,by rw [empty]; simp⟩
  convert old.step r using 1
  omega

theorem position {xs : List Nat} {a : Nat} (order : xs.Pairwise (· < ·))
    (start : ∀ v ∈ xs, a ≤ v) (get : xs[j]? = some e) : a + j ≤ e := by
  induction xs generalizing a j with
  | nil => simp at get
  | cons x xs ih =>
    have first := start x List.mem_cons_self
    cases j with
    | zero =>
      rw [List.getElem?_cons_zero,Option.some.injEq] at get
      omega
    | succ j =>
      obtain ⟨lt,tail⟩ := List.pairwise_cons.mp order
      have bound := ih (a := x+1) (j := j) tail (fun v mem ↦ lt v mem) get
      omega

theorem counter {g : Public.Group (User m) Syntax.UnitSuite} {u : User m}
    (ok : Target.Sizes (some g) j) (idx : g.index u c = some e) : c ≤ e+1 := by
  rw [Public.Group.index] at idx
  split at idx
  next base =>
    have order : (g.sent u).Pairwise (· < ·) :=
      List.pairwise_reverse.mpr (Finset.sortedGT_sort _).pairwise
    have start : ∀ v ∈ g.sent u, 1 ≤ v := by
      intro v hv
      simp only [Public.Group.sent,List.mem_reverse,Finset.mem_sort,Finset.mem_filter] at hv
      exact (ok.span v hv.1).1
    have bound := position order start idx
    have small : g.base u ≤ 1 := by unfold Public.Group.base; split <;> decide
    omega
  contradiction

def Ordered (d : Target.Choice m q) :=
  d.2.1.val ≤ d.2.2.1.val+1 ∧ d.2.2.1.val+2 ≤ d.2.2.2.val

variable {d : Target.Choice m q}

theorem required {v : Target.ViewState (User m)} {u : User m} (time : Budget v.1 j)
    (hit : Target.Required d j v (.challenge u c)) : Ordered d := by
  obtain ⟨yes,_,hc,he,hj⟩ := hit u c rfl
  obtain ⟨s,past⟩ := v
  rcases time with empty|⟨pos,ok⟩
  · change s = none at empty
    subst s
    change (Syntax.step none (.challenge u c)).op = _ at he
    exact (Nat.succ_ne_zero _ he.symm).elim
  obtain ⟨_,_,_,le⟩ := Target.limited ok yes
  rw [he] at le
  refine ⟨?_,by omega⟩
  cases s with
  | none => exact (Nat.succ_ne_zero _ he.symm).elim
  | some g =>
    change (g.index u c).getD 0 = _ at he
    cases idx : g.index u c with
    | none => simp [idx] at he
    | some e =>
      simp only [idx,Option.getD_some] at he
      have ord := counter ok idx
      omega

theorem execute {Ω S R : Type} (G : Game (User m) Ω S R) (k : Nat) (ω : Ω)
    (w : Nat → Bool) (l : Nat) (s : S) {a : Strategy (User m) R}
    {v : Target.ViewState (User m)} (time : Budget v.1 j) (fixed : Target.Fixed d j v a)
    {u : User m} (ask : Query.challenge u c e ∈ (G.execute k ω w l s a).log) : Ordered d := by
  induction a generalizing l s j v with
  | stop => contradiction
  | ask r next ih =>
    rw [Target.Fixed] at fixed
    let ans := G.call k ω s r (if r.cost = 0 then none else some (w l))
    rw [Game.execute,Transcript.record,List.mem_cons] at ask
    rcases ask with first|tail
    · cases r with
      | challenge => exact required time fixed.1
      | _ => contradiction
    exact ih ans.reply _ _ (v := Target.advance v r) (step time r) (fixed.2 ans.reply) tail

theorem ordered {Ω S R : Type} (G : Game (User m) Ω S R) (k : Nat) (ω : Ω)
    (w : Nat → Bool) {A : Game.Player (User m) R} (before : Target.Before d A)
    {u : User m} (ask : Query.challenge u c e ∈ (G.run A k w ω).log) : Ordered d :=
  execute G k ω w 0 (G.init k ω).1 (.inl rfl) (before (G.init k ω).2) ask

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Timeline
