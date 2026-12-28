module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Warm (Outcome End)
open Common.Route.Adaptive.Prefix (actual required)
open Common.Route.Adaptive.Prefix.Auto (follow)

variable {m n q h k j d : Nat} {a : User m}

open MeasureTheory SingleChallenge

theorem Extends.real {s w : Transcript U}
    (ok : Extends (Public.visible s) (Public.visible w)) : Extends s w :=
  ⟨ok.graph,ok.guess,ok.record⟩

theorem Extends.group {s w : Transcript (User m)} (ok : Extends s w)
    (a b : User m) (xs : List (User m)) (p k : Nat) (requested : User m → Bool) :
    GroupEvent a b xs p k requested s ↔ GroupEvent a b xs p k requested w := by
  simp only [GroupEvent, ok.compromise, Screen.Accept, ok.accepted,
    Screen.Marked, IsUpdate, ok.challenge, ok.update]

variable (D : Data (User m) (Draw P m q h) P (n+1)) (f : Transform (Draw P m q h) (n+1))
    (x : Draw P m q h) (t : Nat → Bits (n+1)) (w : Nat → Bool) (k : Nat)

local notation "I" => D.publicInputs x
local notation "act" => Common.Route.Adaptive.Prefix.actual D f x t w k
local notation "go" => follow D f x t w k

variable (B : Plan P n a) (ok : B.Fits q)

local notation "z" => chosen D f x k B
include ok

theorem selected (pos : 0 < k) (le : k ≤ (z).last.late) (requested : User m → Bool) :
    GroupEvent a (z).last.second (z).last.others (z).early k requested
      ((D.derived f).game.run B.player k (fun _ ↦ false) (x,t)) ↔
      B.vote (requested a) = true ∧ ∀ j < (z).last.others.length+2,
        t j 0 = marks a (z).last.second (z).last.others requested j := by
  have matched := (aligned D f x t (fun _ ↦ false) k B ok).real
  have fit := end_cost D f x k B ok
  exact (matched.group a (z).last.second (z).last.others (z).early k requested).trans (Machine.score (z).early Warm.watch D f k (z).last.late x t
    (fun _ ↦ false) B.vote (z).last.distinct (Nat.succ_le_succ fit) (fun _ ↦ rfl) pos le requested)

variable (echo : B.vote = id)
include echo

theorem accepted :
    let run := (D.derived f).game.run B.player k w (x,t)
    Game.Accept k true run ↔ 0 < k ∧ k ≤ (z).last.late ∧ run.guess = true := by
  have fit := end_cost D f x k B ok
  have matched := (aligned D f x t w k B ok).real
  rw [echo] at matched
  intro run
  unfold run
  rw [matched.accepted,matched.guess]
  exact Machine.accepted_iff (z).early Warm.watch D f k (z).last.late w (z).last.distinct
    (Nat.succ_le_succ fit) x t

theorem ideal :
    Game.Accept k true ((D.derived f).game.run B.player k (fun _ ↦ false) (x,t)) ↔
      (0 < k ∧ k ≤ (z).last.late) ∧ t 0 0 = true := by
  have same := accepted D f x t (fun _ ↦ false) k B ok echo
  dsimp only at same
  rw [same, ← and_assoc]
  apply and_congr_right
  rintro ⟨pos,le⟩
  have matched := (aligned D f x t (fun _ ↦ false) k B ok).real
  have active := (Machine.selected (z).early Warm.watch D f k (z).last.late x t
    (fun _ ↦ false) B.vote (z).last.distinct (Nat.succ_le_succ (end_cost D f x k B ok))
    (fun _ ↦ rfl) pos le).1
  exact iff_of_eq (congrArg (· = true) (matched.guess.trans (active.trans
    (congrFun echo (t 0 0)))))

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (μ : Measure (Draw P m q h))

theorem rate :
    (D.derived f).game.outputProb (law μ (uniform (n+1))) B.player k true (fun _ ↦ false) =
      μ.real {y | 0 < k ∧ k ≤ (chosen D f y k B).last.late} * (1/2) := by
  refine Eq.trans ?_ (Adaptive.bit_law (n := n) μ
    {y | 0 < k ∧ k ≤ (chosen D f y k B).last.late} true)
  apply congrArg (law μ (uniform (n+1))).real
  ext ⟨y,r⟩
  exact ideal D f y r k B ok echo

omit echo in
theorem joint (s : Outcome a) (requested : User m → Bool) (pos : 0 < k) (le : k ≤ s.last.late) :
    (law μ (uniform (n+1))).real {ω | chosen D f ω.1 k B = s ∧
      GroupEvent a s.last.second s.last.others s.early k requested
        ((D.derived f).game.run B.player k (fun _ ↦ false) ω)} =
      if B.vote (requested a) then μ.real {y | chosen D f y k B = s} *
        (1/2)^(s.last.others.length+2) else 0 := by
  have eq : {ω | chosen D f ω.1 k B = s ∧
      GroupEvent a s.last.second s.last.others s.early k requested
        ((D.derived f).game.run B.player k (fun _ ↦ false) ω)} =
      {ω | chosen D f ω.1 k B = s ∧ B.vote (requested a) = true ∧
        ∀ i < s.last.others.length+2,
          ω.2 i 0 = marks a s.last.second s.last.others requested i} := by
    ext ⟨x,t⟩
    simp only [Set.mem_ofPred_eq]
    apply and_congr_right
    intro hit
    subst s
    exact selected D f x t k B ok pos le requested
  rw [eq]
  cases B.vote (requested a) with
  | true =>
    simp only [true_and, ite_true]
    exact first_bits (n := n) μ {y | chosen D f y k B = s} (s.last.others.length+2)
      (marks a s.last.second s.last.others requested)
  | false => simp

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
