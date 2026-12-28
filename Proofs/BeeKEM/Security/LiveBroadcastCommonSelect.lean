module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonGroup

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Adaptive
open Adaptive.Continuation.Filtered (answer_slot spot)

variable {n : Nat} [DecidableEq U] (a b : U) (xs : List U) (p : Nat) (watch : Watch)

def codes (hs : List (Response U P n)) (j : Fin (xs.length+2)) : Bits n :=
  ((hs[spot a b xs p watch j.val + 1]?).bind readResult).getD (fun _ ↦ false)

def values (out : Public.Root U P → Bits n)
    (t : Nat → Bits n) (w : Nat → Bool) (g : Public.Group U P)
    (j : Fin (xs.length+2)) : Bits n :=
  returned out t w j.val (a :: b :: xs)[j.val] (target p xs.length + j.val)
    (g.net.materialize g.seen)

theorem read_table (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
    (t : Nat → Bits n) (w : Nat → Bool) (g : Public.Group U P) :
    codes a b xs p watch (before a b xs p watch I k out t w g) =
      values a b xs p out t w g := by
  funext j
  have lt : j.val < (a :: b :: xs).length := j.isLt
  simp only [codes, before, Adaptive.start, Broadcast.middle, spot,
    List.cons_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [Continuation.response_length]; omega),
      Continuation.response_length, Nat.add_sub_cancel_left, answer_slot I out t w _ _ _ _ _ _ _ lt,
      Nat.zero_add]
  rfl

abbrev Selector (U : Type) (n more : Nat) := (Fin (more+2) → Bits n) → U → Bool

def decideGroup (r : Nat) (choose : Selector U n xs.length)
    (hs : List (Response U P n)) : Individual.Plan U r :=
  Individual.selective r (choose (codes a b xs p watch hs))

def playGroup (r : Nat) (choose : Selector U n xs.length) : Game.Player U (Response U P n) :=
  group a b xs p watch (decideGroup a b xs p watch r choose) (fun _ ↦ true)

variable {a b xs} {Ω : Type} (D : Data U Ω P n) (f : Transform Ω n) (x : Ω)
    (t : Nat → Bits n) (w : Nat → Bool) (k r : Nat)
    (choose : Selector U n xs.length) (good : (a :: b :: xs).Nodup)

include good

theorem chosen_group :
    let I := D.publicInputs x
    let tr := (D.derived f).game.run (playGroup a b xs p watch r choose) k w (x,t)
    ∃ g, Prepared a b xs p g ∧ Individual.Realized I a b xs p watch
      (Individual.selective r (choose (values a b xs p (output D f x) t w g))) tr := by
  obtain ⟨g, ready, done⟩ := group_realized p watch (decideGroup a b xs p watch r choose)
    k t w D f x good
  unfold decideGroup at done
  rw [read_table] at done
  exact ⟨g,ready,done⟩

theorem chosen_ideal (ideal : ∀ j : Fin (xs.length+2), w j.val = false) :
    Individual.Realized (D.publicInputs x) a b xs p watch
      (Individual.selective r (choose (fun j ↦ t j.val)))
      ((D.derived f).game.run (playGroup a b xs p watch r choose) k w (x,t)) := by
  obtain ⟨g, _, done⟩ := chosen_group p watch D f x t w k r choose good
  have eq : values a b xs p (output D f x) t w g = fun j ↦ t j.val := by
    funext j
    simp only [values, returned, ideal j, Bool.false_eq_true, ite_false]
  rw [eq] at done
  exact done

def GroupEvent (a b : U) (xs : List U) (p k : Nat) (leak : U → Bool) (tr : Transcript U) : Prop :=
  let us := a :: b :: xs
  let e := target p xs.length
  Query.compromise a (earlyView (p+1)) ∈ tr.log ∧
    (∀ u i, (u,i) ∈ us.zipIdx e → Screen.Accept k (i-1) tr) ∧
    ∀ y ∈ us, (∃ v, Query.compromise y v ∈ tr.log ∧ Individual.Seen us e v) ↔ leak y = true

omit good in
theorem selective_ready {leak : U → Bool} {I : Public.Inputs U P} {tr : Transcript U}
    (done : Individual.Realized I a b xs p watch (Individual.selective r leak) tr)
    (pos : 0 < k) (le : k ≤ r) : GroupEvent a b xs p k leak tr := by
  refine ⟨done.early, fun _ _ hit ↦ (done.scored k hit).mpr ?_,
    fun _ mem ↦ done.disclosed.trans (and_iff_right mem)⟩
  intro u _ chosen
  change leak u = true at chosen
  exact ⟨pos, by simpa [Individual.selective, Individual.Plan.times, chosen] using le⟩

theorem ideal_event (ideal : ∀ j : Fin (xs.length+2), w j.val = false)
    (pos : 0 < k) (le : k ≤ r) :
    GroupEvent a b xs p k (choose (fun j ↦ t j.val))
      ((D.derived f).game.run (playGroup a b xs p watch r choose) k w (x,t)) :=
  selective_ready p watch k r (chosen_ideal p watch D f x t w k r choose good ideal) pos le

theorem original_event (ideal : ∀ j : Fin (xs.length+2), w j.val = false)
    (pos : 0 < k) (le : k ≤ r) :
    GroupEvent a b xs p k (choose (fun j ↦ t j.val))
      (D.controller.source.game.run (playGroup a b xs p watch r choose) k w (x,t)) := by
  rw [← D.original]
  exact ideal_event p watch D Data.unchanged x t w k r choose good ideal pos le
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
