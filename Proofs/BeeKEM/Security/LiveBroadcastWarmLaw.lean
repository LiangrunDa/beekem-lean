module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n q h d : Nat} {a : User m}

open MeasureTheory SingleChallenge

variable {Ω : Type} (D : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1))
    (k : Nat) (plan : Policy P a) (ok : Fits q plan) (x : Ω) (t : Nat → Bits (n+1))

def chosen (D : Data (User m) Ω P (n+1)) (k : Nat) (plan : Policy P a) (x : Ω) :=
  selected (D.publicInputs x) k plan

include ok

theorem accepted_iff (w : Nat → Bool) :
    let r := (chosen D k plan x).last.late
    let tr := (D.derived f).game.run (player n plan id) k w (x,t)
    Game.Accept k true tr ↔ 0 < k ∧ k ≤ r ∧ tr.guess = true := by
  let z := chosen D k plan x
  have enough : z.stage.budget ≤ q := covered _ _ _ ok
  let tr := (D.derived f).game.run (player n plan id) k w (x,t)
  change Game.Accept k true (Public.visible tr) ↔
    0 < k ∧ k ≤ z.last.late ∧ (Public.visible tr).guess = true
  unfold tr
  rw [same_run k id D f x t w plan ok]
  exact Machine.accepted_iff z.early watch D f k z.last.late w z.last.distinct
    (Nat.succ_le_succ enough) x t

theorem score (vote : Bool → Bool) (pos : 0 < k) (le : k ≤ (chosen D k plan x).last.late)
    (requested : User m → Bool) :
    let z := chosen D k plan x
    let tr := (D.derived f).game.run (player n plan vote) k (fun _ ↦ false) (x,t)
    GroupEvent a z.last.second z.last.others z.early k requested tr ↔
      vote (requested a) = true ∧ ∀ i < z.last.others.length+2,
        t i 0 = marks a z.last.second z.last.others requested i := by
  let z := chosen D k plan x
  have enough : z.stage.budget ≤ q := covered _ _ _ ok
  let tr := (D.derived f).game.run (player n plan vote) k (fun _ ↦ false) (x,t)
  change GroupEvent _ _ _ _ _ _ (Public.visible tr) ↔ _
  unfold tr
  rw [same_run k vote D f x t _ plan ok]
  exact Machine.score z.early watch D f k z.last.late x t (fun _ ↦ false) vote
    z.last.distinct (Nat.succ_le_succ enough) (fun _ ↦ rfl) pos le requested

theorem ideal :
    let z := chosen D k plan x
    let tr := (D.derived f).game.run (player n plan id) k (fun _ ↦ false) (x,t)
    Game.Accept k true tr ↔ (0 < k ∧ k ≤ z.last.late) ∧ t 0 0 = true := by
  let z := chosen D k plan x
  have enough : z.stage.budget ≤ q := covered _ _ _ ok
  have same := accepted_iff D f k plan ok x t (fun _ ↦ false)
  dsimp only at same ⊢
  rw [same, ← and_assoc]
  apply and_congr_right
  rintro ⟨pos,le⟩
  have eq := congrArg Transcript.guess (same_run k id D f x t (fun _ ↦ false) plan ok)
  have bit := (Machine.selected z.early watch D f k z.last.late x t (fun _ ↦ false)
    id z.last.distinct (Nat.succ_le_succ enough) (fun _ ↦ rfl) pos le).1
  exact iff_of_eq (congrArg (· = true) (eq.trans bit))

variable [MeasurableSpace Ω] (μ : Measure Ω)

theorem rate :
    (D.derived f).game.outputProb (law μ (uniform (n+1))) (player n plan id) k true
      (fun _ ↦ false) =
      μ.real {x | 0 < k ∧ k ≤ (chosen D k plan x).last.late} * (1/2) := by
  refine Eq.trans ?_ (Adaptive.bit_law (n := n) μ
    {x | 0 < k ∧ k ≤ (chosen D k plan x).last.late} true)
  apply congrArg (law μ (uniform (n+1))).real
  ext ⟨x,t⟩
  exact ideal D f k plan ok x t

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm
