module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonReachable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Machine

open Adaptive MeasureTheory SingleChallenge

variable {Ω : Type} {n : Nat} [DecidableEq U] {a b : U} {xs : List U}
    (p : Nat) (watch : Watch) (D : Data U Ω P (n+1)) (f : Transform Ω (n+1))
    (k r : Nat) (w : Nat → Bool) (good : (a :: b :: xs).Nodup)
    {q : Nat} (room : Broadcast.capacity xs.length p r + 1 ≤ q)

noncomputable def ideal (r k : Nat) : ℝ := if 0 < k ∧ k ≤ r then 1/2 else 0

include good room

theorem accepted_iff (x : Ω) (t : Nat → Bits (n+1)) :
    let A := (run P n a b xs p r watch id).player q
    let tr := (D.derived f).game.run A k w (x,t)
    Game.Accept k true tr ↔ 0 < k ∧ k ≤ r ∧ tr.guess = true := by
  obtain ⟨g, _, answer, count⟩ := result p watch D f k r x t w id good room
  let vals := values a b xs p (output D f x) t w g
  refine ⟨fun score ↦ ?_, fun h ↦ ?_⟩
  · have chosen : independently a b xs vals a = true :=
      (initial_bit _ _ _ _).trans (answer.symm.trans score.2)
    have enough := ((count score.2).counted k).mp score
    obtain ⟨pos, le⟩ := enough a List.mem_cons_self chosen
    refine ⟨pos, ?_, score.2⟩
    change k ≤ (Individual.selective r (independently a b xs vals)).times a at le
    simpa [Individual.selective, Individual.Plan.times, chosen] using le
  · apply ((count h.2.2).counted k).mpr
    intro u _ chosen
    change independently a b xs vals u = true at chosen
    change 0 < k ∧ k ≤ (Individual.selective r (independently a b xs vals)).times u
    exact ⟨h.1, by simpa [Individual.selective, Individual.Plan.times, chosen] using h.2.1⟩

variable [MeasurableSpace Ω] (μ : Measure Ω)

theorem inactive (outside : ¬(0 < k ∧ k ≤ r)) :
    let A := (run P n a b xs p r watch id).player q
    (D.derived f).game.outputProb (law μ (uniform (n+1))) A k true w = 0 := by
  intro A
  have empty : {ω | Game.Accept k true ((D.derived f).game.run A k w ω)} = ∅ := by
    ext ⟨x,t⟩
    apply iff_false_intro
    intro score
    have ok := (accepted_iff p watch D f k r w good room x t).mp score
    exact outside ⟨ok.1, ok.2.1⟩
  rw [Game.outputProb, empty, measureReal_empty]

variable [IsProbabilityMeasure μ]

theorem ideal_probability :
    let A := (run P n a b xs p r watch id).player q
    (D.derived f).game.outputProb (law μ (uniform (n+1))) A k true (fun _ ↦ false) = ideal r k := by
  unfold ideal
  by_cases ok : 0 < k ∧ k ≤ r
  · rw [ite_eq_left ok]
    exact half p watch D f k r (fun _ ↦ false) good room (fun _ ↦ rfl) ok.1 ok.2 μ
  · rw [ite_eq_right ok]
    exact inactive p watch D f k r _ good room μ ok

theorem ideal_original :
    let A := (run P n a b xs p r watch id).player q
    D.controller.source.game.outputProb (law μ (uniform (n+1))) A k true (fun _ ↦ false) = ideal r k := by
  rw [← D.original]
  exact ideal_probability p watch D Data.unchanged k r good room μ

end Machine
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
