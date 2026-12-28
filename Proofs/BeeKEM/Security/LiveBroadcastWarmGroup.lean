module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmStopRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n q h d : Nat} {a : User m}

open MeasureTheory SingleChallenge

variable {Ω : Type} [MeasurableSpace Ω] (D : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1))
    (plan : Policy P a) (vote : Bool → Bool) (k : Nat) (requested : User m → Bool)

def groupWith (z : Outcome a) (ω : Coins Ω (Bits (n+1))) : Prop :=
  chosen D k plan ω.1 = z ∧
    GroupEvent a z.last.second z.last.others z.early k requested
      ((D.derived f).game.run (player n plan vote) k (fun _ ↦ false) ω)

variable (ok : Fits q plan) (μ : Measure Ω)
include ok

theorem joint (z : Outcome a) (pos : 0 < k) (le : k ≤ z.last.late) :
    (law μ (uniform (n+1))).real {ω | groupWith D f plan vote k requested z ω} =
      if vote (requested a) then μ.real {x | chosen D k plan x = z} *
        (1/2)^(z.last.others.length+2) else 0 := by
  have eq : {ω | groupWith D f plan vote k requested z ω} =
      {ω | chosen D k plan ω.1 = z ∧ vote (requested a) = true ∧
        ∀ i < z.last.others.length+2,
          ω.2 i 0 = marks a z.last.second z.last.others requested i} := by
    ext ⟨x,t⟩
    simp only [Set.mem_ofPred_eq, groupWith]
    apply and_congr_right
    intro eq
    subst z
    exact score D f k plan ok x t vote pos le requested
  rw [eq]
  cases vote (requested a) with
  | true =>
    simp only [true_and, ite_true]
    exact first_bits (n := n) μ {x | chosen D k plan x = z} (z.last.others.length+2)
      (marks a z.last.second z.last.others requested)
  | false => simp

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm
