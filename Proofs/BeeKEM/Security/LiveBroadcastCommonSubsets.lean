module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonSelect

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

variable {n p r k : Nat} {a b : U} {xs : List U} {tr : Transcript U}
    {actual requested : U → Bool}

theorem GroupEvent.iff (known : GroupEvent a b xs p k actual tr) :
    GroupEvent a b xs p k requested tr ↔ ∀ u ∈ a :: b :: xs, actual u = requested u := by
  refine ⟨fun h u mem ↦ Bool.eq_iff_iff.mpr ((known.2.2 u mem).symm.trans (h.2.2 u mem)),
    fun same ↦ ⟨known.1, known.2.1, fun u mem ↦ ?_⟩⟩
  rw [← same u mem]
  exact known.2.2 u mem

variable [DecidableEq U]

def independently (a b : U) (xs : List U) : Selector U (n+1) xs.length :=
  let us := a :: b :: xs
  fun vals u ↦
    if h : us.idxOf u < us.length then vals ⟨us.idxOf u, h⟩ 0 else false

def marks (a b : U) (xs : List U) (requested : U → Bool) (i : Nat) : Bool :=
  if h : i < (a :: b :: xs).length then requested (a :: b :: xs)[i] else false

theorem selection_iff (good : (a :: b :: xs).Nodup) (requested : U → Bool)
    (t : Nat → Bits (n+1)) :
    (∀ u ∈ a :: b :: xs, independently a b xs (fun j ↦ t j.val) u = requested u) ↔
      ∀ j < xs.length+2, t j 0 = marks a b xs requested j := by
  constructor
  · intro pick j lt
    have h : j < (a :: b :: xs).length := lt
    have same := pick _ (List.getElem_mem h)
    simp only [independently, good.idxOf_getElem j h, h, ↓reduceDIte] at same
    simpa only [marks, h, ↓reduceDIte] using same
  · intro bits u mem
    have h := List.idxOf_lt_length_of_mem mem
    have eq := bits _ h
    simpa only [independently, marks, h, ↓reduceDIte, List.getElem_idxOf h] using eq

variable {Ω : Type} (D : Data U Ω P (n+1)) (f : Transform Ω (n+1))
    (p : Nat) (watch : Watch) (k r : Nat) (good : (a :: b :: xs).Nodup)
    (w : Nat → Bool) (ideal : ∀ j : Fin (xs.length+2), w j.val = false)
    (pos : 0 < k) (le : k ≤ r) (requested : U → Bool)

include good ideal pos le

theorem selection (x : Ω) (t : Nat → Bits (n+1)) :
    GroupEvent a b xs p k requested
      ((D.derived f).game.run (playGroup a b xs p watch r (independently a b xs)) k w (x,t)) ↔
      ∀ j < xs.length+2, t j 0 = marks a b xs requested j := by
  have hit := ideal_event p watch D f x t w k r (independently a b xs) good ideal pos le
  exact hit.iff.trans (selection_iff good requested t)

theorem selection_original (x : Ω) (t : Nat → Bits (n+1)) :
    GroupEvent a b xs p k requested
      (D.controller.source.game.run (playGroup a b xs p watch r (independently a b xs)) k w (x,t)) ↔
      ∀ j < xs.length+2, t j 0 = marks a b xs requested j := by
  rw [← D.original]
  exact selection D Data.unchanged p watch k r good w ideal pos le requested x t
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
