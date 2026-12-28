module

public import Proofs.BeeKEM.Security.CommonCostBitRoutine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Measured

open Live.Wave IdealSecret Wide
open Adaptive.Continuation (response_length)
open Adaptive.Continuation.Filtered (spot contest ballot inspect challenge_slot answer_slot)
open Select.Meter.Actor (BitReader)

variable {U Ω : Type} {P : Suite} {n q : Nat} [DecidableEq U]
    (a b : U) (xs : List U) (p r : Nat) (watch : Watch)
    (j : Fin (a :: b :: xs).length) (axis : Fin n) (vote : Bool → Bool)

def run (P : Suite) :=
  actor P (requests a b xs p r watch) (spot a b xs p watch j.val+1) axis vote

theorem fits : spot a b xs p watch j.val+1 ≤ Broadcast.capacity xs.length p r+1 := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp (challenge_slot a b xs p r watch j.val j.isLt)
  exact Nat.le_trans lt (Broadcast.length a b xs p r watch)

theorem compiled (P : Suite) (room : Broadcast.capacity xs.length p r+1 ≤ q) :
    (run a b xs p r watch j axis vote P).player q =
      contest a b xs p r watch j.val (fun z ↦ vote (z axis)) :=
  player _ _ _ _ _ ((Broadcast.length _ _ _ _ _ _).trans room)

theorem run_within (P : Suite) (room : Broadcast.capacity xs.length p r+1 ≤ q) :
    (run a b xs p r watch j axis vote P).Within q (price q) :=
  within _ _ _ _ _ ((Broadcast.length _ _ _ _ _ _).trans room)
    ((fits _ _ _ _ _ _ _).trans room)

theorem run_reads (P : Suite) (q : Nat) :
    Public.ReadsBits ((run a b xs p r watch j axis vote P).player q) 1 :=
  BitReader.reads _ _ _ _

variable {a b xs} (good : (a :: b :: xs).Nodup)
    (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
    (t : Nat → Bits n) (w : Nat → Bool)

include good

theorem answers_all :
    let us := a :: b :: xs
    let e := target p xs.length
    ∃ g, Prepared a b xs p g ∧ ∀ l : Fin us.length,
      (responses I k out t w (none,∅) 0 (requests a b xs p r watch))[spot a b xs p watch l.val]? =
        some (.inr (some (returned out t w l.val us[l.val] (e+l.val)
          (g.net.materialize g.seen)))) := by
  obtain ⟨g,start,ready⟩ := prepare I k p watch good
  refine ⟨g,ready,fun l ↦ ?_⟩
  rw [requests,session,responses_split,responses_split,responses_split,start.state,start.log,
    setup_count good,Nat.add_zero,middle_responses I k out t w ready]
  simp only [Broadcast.middle,spot,List.append_assoc]
  rw [List.getElem?_append_right (by rw [response_length]; omega),response_length,
    Nat.add_sub_cancel_left]
  simpa only [Nat.zero_add] using answer_slot I out t w (counter a (target p xs.length))
    (g.net.materialize g.seen) g (target p xs.length) 0 _ l.val l.isLt

variable (D : Data U Ω P n) (f : Transform Ω n) (x : Ω)
    (room : Broadcast.capacity xs.length p r+1 ≤ q)

include room

theorem executed :
    let A := (run a b xs p r watch j axis vote P).player q
    let tr := (D.derived f).game.run A k w (x,t)
    let us := a :: b :: xs
    let e := target p xs.length
    let ys := responses (D.publicInputs x) k (output D f x) t w (none,∅) 0
      (requests a b xs p r watch)
    challengeCount tr.log = us.length ∧
    ∃ g, Prepared a b xs p g ∧
      let val := fun l : Fin us.length ↦ returned (output D f x) t w l.val us[l.val] (e+l.val)
        (g.net.materialize g.seen)
      (∀ l, ys[spot a b xs p watch l.val]? = some (.inr (some (val l)))) ∧
      tr.guess = vote (val j axis) ∧
      ∀ l < us.length, Screen.Accept k (e+l-1) tr ↔ 0 < k ∧ k ≤ r ∧ vote (val j axis) = true := by
  intro A tr us e ys
  obtain ⟨g,ready,answers⟩ := answers_all p r watch good (D.publicInputs x) k (output D f x) t w
  let val := fun l : Fin us.length ↦ returned (output D f x) t w l.val us[l.val] (e+l.val)
    (g.net.materialize g.seen)
  let judge : Round.Judge U P n := ballot a b xs p watch j.val (fun z ↦ vote (z axis))
  have eq : A = Broadcast.player a b xs p r watch judge := compiled _ _ _ _ _ _ _ _ _ _ room
  have seen : Reached P a b xs p r watch tr.dag tr.log := by
    unfold tr
    rw [eq]
    exact Broadcast.derived D f k p r watch good w (x,t) judge
  have guess : tr.guess = vote (val j axis) := by
    obtain ⟨_,_,_,_,trace⟩ := Broadcast.run (D.publicInputs x) k p r watch good
    unfold tr
    rw [eq]
    refine (congrArg Transcript.guess (trace.derived t w D f x judge)).trans ?_
    simp only [judge,ballot,inspect,List.getElem?_cons_succ,answers j]
    rfl
  refine ⟨seen.count,g,ready,answers,guess,fun l lt ↦ ⟨fun yes ↦ ?_,fun yes ↦ ?_⟩⟩
  · exact ⟨((seen.predicate k).mp yes.1.1).1,((seen.predicate k).mp yes.1.1).2,
      guess.symm.trans yes.1.2⟩
  · have sub : e+l-1+1 = e+l := by unfold e target; omega
    obtain ⟨challenge,update⟩ := seen.event (item e lt)
    refine ⟨⟨(seen.predicate k).mpr ⟨yes.1,yes.2.1⟩,guess.trans yes.2.2⟩,
      ⟨us[l],counter a e us[l],?_⟩,us[l],?_⟩
    · rw [sub]; exact challenge
    · rw [sub]; exact update

theorem original :
    let A := (run a b xs p r watch j axis vote P).player q
    let tr := D.controller.source.game.run A k w (x,t)
    let us := a :: b :: xs
    let e := target p xs.length
    let ys := responses (D.publicInputs x) k (D.rootOutput x) t w (none,∅) 0
      (requests a b xs p r watch)
    challengeCount tr.log = us.length ∧
    ∃ g, Prepared a b xs p g ∧
      let val := fun l : Fin us.length ↦ returned (D.rootOutput x) t w l.val us[l.val] (e+l.val)
        (g.net.materialize g.seen)
      (∀ l, ys[spot a b xs p watch l.val]? = some (.inr (some (val l)))) ∧
      tr.guess = vote (val j axis) ∧
      ∀ l < us.length, Screen.Accept k (e+l-1) tr ↔ 0 < k ∧ k ≤ r ∧ vote (val j axis) = true := by
  rw [← D.original]
  exact executed p r watch j axis vote good k t w D Data.unchanged x room

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Measured
