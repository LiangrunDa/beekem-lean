module

public import Proofs.BeeKEM.PPT.Frontier.PoolFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Paths

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private (Tagged)
open IdealSecret SingleChallenge

private theorem view_visible {M n : Nat} {P : Suite} {Ω : Type}
    (D : Data (User M) Ω P n) (f : Transform Ω n) (k : Nat)
    (A : Veil.Player (User M) P n) (x : Ω) (p : ReadTree.Policy (Bits n)) :
    TracePlan.Visible (Screen.view D f k (VisibleRoute.run A) x p) := by
  obtain ⟨y,eq,_⟩ := Screen.simulate (fun _ ↦ true) D f k (VisibleRoute.run A) x p
  rw [eq,VisibleRoute.actual]
  exact VisibleRoute.visible ((D.derived f).game.run (VisibleRoute.limit A) k (fun _ ↦ false) (x,y))

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

theorem flex_visible (S : Setup P bits) (T : Tagged P bits m q σ r) (z k : Nat)
    (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (bit : Bool)
    (j : Training.Draws S m q z) :
    TracePlan.Visible (Training.actual S true
      (Training.flexActors (HistoryClient.flex S (HistoryClient.zero r) T)) z k a i bit j) := by
  simp only [Training.actual,Training.observed,Training.flexActors,HistoryClient.flex_play,
    HistoryClient.zero,VisibleRoute.Prefix.zero]
  exact view_visible _ _ _ _ _ _

theorem raw_visible (S : Setup P bits) (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat)
    (z k : Nat) (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (bit : Bool)
    (j : Training.Draws S m q z) :
    TracePlan.Visible (Training.actual S false
      (Training.rawActors q (HistoryClient.raw S q (HistoryClient.zero r) D)) z k a i bit j) := by
  simp only [Training.actual,Training.observed,Training.rawActors,HistoryClient.raw_play,
    HistoryClient.zero,VisibleRoute.Prefix.zero]
  exact view_visible _ _ _ _ _ _

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Paths
