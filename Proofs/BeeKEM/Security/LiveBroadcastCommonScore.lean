module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Adaptive
open Adaptive.Continuation.Filtered (answer_slot spot)

variable {n : Nat} [DecidableEq U] (a b : U) (xs : List U) (p : Nat) (watch : Watch)

theorem read_append (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
    (t : Nat → Bits n) (w : Nat → Bool) (g : Public.Group U P) (tail : List (Response U P n)) :
    codes a b xs p watch (before a b xs p watch I k out t w g ++ tail) =
      values a b xs p out t w g := by
  funext j
  have lt : j.val < (a :: b :: xs).length := j.isLt
  simp only [codes, before, Adaptive.start, Broadcast.middle, spot, List.append_assoc,
    List.cons_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [Continuation.response_length]; omega),
      Continuation.response_length, Nat.add_sub_cancel_left, answer_slot I out t w _ _ _ _ _ _ _ lt,
      Nat.zero_add]
  rfl

theorem initial_bit (vals : Fin (xs.length+2) → Bits (n+1)) :
    independently a b xs vals a = vals ⟨0, by omega⟩ 0 := by
  simp only [independently, List.idxOf_cons_self, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte]

namespace Machine

variable {a b xs} {Ω : Type} (D : Data U Ω P (n+1)) (f : Transform Ω (n+1))
    (k r : Nat) (x : Ω) (t : Nat → Bits (n+1)) (w : Nat → Bool)
    (vote : Bool → Bool) (good : (a :: b :: xs).Nodup) {q : Nat}
    (room : Broadcast.capacity xs.length p r + 1 ≤ q)

include good room

theorem result :
    let I := D.publicInputs x
    let A := (run P n a b xs p r watch vote).player q
    let tr := (D.derived f).game.run A k w (x,t)
    ∃ g, Prepared a b xs p g ∧
      let vals := values a b xs p (output D f x) t w g
      tr.guess = vote (vals ⟨0, by omega⟩ 0) ∧
      (tr.guess = true → Individual.Realized I a b xs p watch
        (Individual.selective r (independently a b xs vals)) tr) := by
  let choose := decideGroup (P := P) a b xs p watch r (independently (n := n) a b xs)
  let guess : Round.Judge U P (n+1) :=
    fun hs ↦ vote (independently a b xs (codes a b xs p watch hs) a)
  obtain ⟨g,d,done,tail,answer⟩ :=
    group_result p watch choose guess k t w D f x good
  rw [run_player _ _ _ _ _ _ _ _ _ room]
  unfold choose decideGroup at done
  rw [read_table] at done
  unfold guess at answer
  rw [read_append, initial_bit] at answer
  exact ⟨g, done.timeline.prepared, answer, fun yes ↦ ⟨g,d,done,yes⟩⟩

variable (ideal : ∀ j : Fin (xs.length+2), w j.val = false)
    (pos : 0 < k) (le : k ≤ r)

include ideal pos le

theorem selected :
    let A := (run P n a b xs p r watch vote).player q
    let tr := (D.derived f).game.run A k w (x,t)
    tr.guess = vote (t 0 0) ∧ (Game.Accept k true tr ↔ vote (t 0 0) = true) ∧
      (vote (t 0 0) = true → GroupEvent a b xs p k
        (independently a b xs (fun j ↦ t j.val)) tr) := by
  obtain ⟨g, _, answer, done⟩ := result p watch D f k r x t w vote good room
  have eq : values a b xs p (output D f x) t w g = fun j ↦ t j.val := by
    funext j
    simp only [values, returned, ideal j, Bool.false_eq_true, ite_false]
  rw [eq] at answer done
  refine ⟨answer, ⟨fun h ↦ answer.symm.trans h.2, fun yes ↦ ?_⟩,
    fun yes ↦ selective_ready p watch k r (done (answer.trans yes)) pos le⟩
  apply ((done (answer.trans yes)).counted k).mpr
  intro u _ chosen
  change independently a b xs (fun j ↦ t j.val) u = true at chosen
  exact ⟨pos, by simpa [Individual.selective, Individual.Plan.times, chosen] using le⟩

theorem score (requested : U → Bool) :
    let A := (run P n a b xs p r watch vote).player q
    let tr := (D.derived f).game.run A k w (x,t)
    GroupEvent a b xs p k requested tr ↔
      vote (requested a) = true ∧ ∀ j < xs.length+2, t j 0 = marks a b xs requested j := by
  intro A tr
  obtain ⟨answer, _, group⟩ := selected p watch D f k r x t w vote good room ideal pos le
  have first (bits : ∀ j < xs.length+2, t j 0 = marks a b xs requested j) :
      t 0 0 = requested a := by simpa [marks] using bits 0 (by omega)
  constructor
  · intro hit
    have yes := (hit.2.1 a (target p xs.length) List.mem_cons_self).1.2
    have value := answer.symm.trans yes
    have bits := (selection_iff good requested t).mp ((group value).iff.mp hit)
    rw [first bits] at value
    exact ⟨value,bits⟩
  · rintro ⟨yes,bits⟩
    rw [← first bits] at yes
    exact (group yes).iff.mpr ((selection_iff good requested t).mpr bits)

end Machine
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
