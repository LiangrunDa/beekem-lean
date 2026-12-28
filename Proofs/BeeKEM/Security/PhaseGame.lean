module

public import Proofs.BeeKEM.Security.PhaseCapture
public import Proofs.BeeKEM.Security.LiveTagged

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {U Ω : Type} {P : Suite} {n k lo hi : Nat}

variable [DecidableEq U]

theorem execute_bound {S : Type} (G : Game U Ω S (Answer U P n)) (κ : Nat)
    (ω : Ω) (w : Nat → Bool) (c : Nat) (s : S) (k hi : Nat) (p : Fin lo → Bits n)
    (g : Seen U P) (qs : List (Query U)) (j : Nat) (a : Play U P n) :
    challengeCount (G.execute κ ω w c s (wrap k hi p g qs j a)).log ≤ hi - max lo j := by
  induction a generalizing c s g qs j with
  | stop => simp [wrap, Game.execute]
  | ask r next ih =>
    rw [wrap, Game.execute]
    dsimp only [Transcript.record]
    rw [challengeCount_cons]
    have h : ∀ {V W : Type} (a : Security.Answer V W) (r : Request U),
        (if (r.record a).isChallenge then 1 else 0) = r.cost := by
      intro V W a r
      cases r <;> rfl
    rw [h]
    refine (Nat.add_le_add_left (ih _ _ _ _ _ (j+r.cost)) _).trans ?_
    cases r with
    | challenge => simp only [send]; split <;> simp only [Request.cost] <;> omega
    | _ => exact Nat.zero_add _ |>.le

theorem budget {S : Type} (G : Game U Ω S (Answer U P n)) (k hi : Nat)
    (p : Fin lo → Bits n) (A : Player U P n) (κ : Nat) :
    G.HybridBudget (player k hi p A) κ (hi-lo) := by
  intro w ω
  simpa only [Nat.max_zero,Game.run,player] using
    execute_bound G κ ω w 0 (G.init κ ω).1 k hi p none [] 0 (A (G.init κ ω).2)

variable (D : Data U Ω P n) (f : Transform Ω n) (A : Player U P n)
  (k : Nat) (p : Fin lo → Bits n) (b : Bool) (ord : lo ≤ hi) (ω : Coins Ω (Bits n))

include ord in
theorem game_capture : Captures lo hi 0 k []
    ((D.derived f).game.run A k (switch (boundary lo hi b)) (attach p ω))
    ((D.derived f).game.run (player k hi p A) k (fun _ ↦ b) ω) := by
  have res := capture (D.publicInputs ω.1) (fun z ↦ f ω.1 z.op (D.rootOutput ω.1 z))
    ω.2 k p b (A (.inl (.ready (D.initial ω.1)))) (none,∅) [] 0 0 ord (by simp)
  change Captures lo hi 0 k []
    (Public.visible ((D.derived f).game.run A k (switch (boundary lo hi b)) (attach p ω)))
    (Public.visible ((D.derived f).game.run (player k hi p A) k (fun _ ↦ b) ω))
  rw [← trace_eq, ← trace_eq]
  exact res

include ord in
theorem game_score :
    Game.Accept k true ((D.derived f).game.run (player k hi p A) k (fun _ ↦ b) ω) ↔
      Game.Accept k true
        ((D.derived f).game.run A k (switch (boundary lo hi b)) (attach p ω)) :=
  (game_capture D f A k p b ord ω).score

end Proofs.BeeKEM.Security.Live.Phase
