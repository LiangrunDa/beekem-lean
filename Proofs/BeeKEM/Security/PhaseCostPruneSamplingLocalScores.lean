module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home

open IdealSecret Wide Wide.Select Wide.Select.Common Batch.Path
open SingleChallenge
open Pack (Feature Online throughRow)
open HeldOut (Trace)
open Phase.Auto (Cuts)
open Cost (Tick)
open Pack.Feature.Recovery (feature)
open Wide.Select.Meter (Actor)

variable {U Ω : Type} {P : Suite} {m n q h k j Q : Nat}

theorem keep (xs : List (Query U)) (le : j + xs.length ≤ Q) :
    windowFrom 0 Q j xs = xs := by
  induction xs generalizing j with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons] at le
    have head : windowEntry 0 Q j a = a := by
      have lt : j < Q := by omega
      cases a <;> simp [windowEntry,lt]
    rw [windowFrom_cons,head,ih]
    split <;> omega

theorem whole [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n)
    {A : Phase.Player U P n} (lim : Game.QueryBound A Q)
    (k : Nat) (J : Partition Q 1) (d : Seed n 1 Q) (ω : Coins Ω (Bits n)) (b : Bool) :
    Captures 0 Q 0 k [] ((D.derived f).game.run A k (fun _ ↦ b) ω)
      ((D.derived f).game.run (Phase.stage J k d A) k (fun _ ↦ b) ω) := by
  let i := (ticket n 1 Q d).1
  let p := truncate ((J.ord i).trans (J.le i)) (ticket n 1 Q d).2
  have left : J.left i = 0 := by rw [Partition.left,Fin.eq_zero i]; exact J.start
  have right : J.right i = Q := by rw [Partition.right,Fin.eq_zero i]; exact J.finish
  have catEq : attach p ω = ω := by
    refine Prod.ext rfl (funext fun j ↦ ?_)
    simp [attach,cat,left]
  have cap := game_capture D f A k p b (J.ord i) ω
  rw [catEq,← show Phase.stage J k d A = Phase.player k (J.right i) p A from rfl] at cap
  rw [left,right] at cap
  have agree : ∀ j < Q, switch (boundary 0 Q b) j = b := by
    intro j lt
    cases b <;> simp [switch,boundary,not_le_of_gt lt]
  rw [(D.derived f).game.run_congr (lim.hybrid _ _) agree ω] at cap
  exact cap

theorem agree_score [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n)
    {A : Phase.Player U P n} (lim : Game.QueryBound A Q)
    (k : Nat) (J : Partition Q 1) (d : Seed n 1 Q) (ω : Coins Ω (Bits n)) (b : Bool) :
    let run := fun Y ↦ (D.derived f).game.run Y k (fun _ ↦ b) ω
    Game.Accept k true (run A) →
      Public.visible (run (Phase.stage J k d A)) = Public.visible (run A) := by
  intro run win
  have h := whole D f lim k J d ω b
  refine Public.visible_eq ⟨h.1,?_,(h.score.mpr win).2.trans win.2.symm⟩ rfl
  exact h.2.1.trans (keep _ (by rw [Nat.zero_add]; exact lim.length _ _ _ _))

theorem scored_eq (D : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) {A : Derived.Tagged P n m q}
    (lim : ∀ tags, Game.QueryBound (A tags) (q+1))
    (k : Nat) (J : Partition (q+1) 1) (d : Seed n 1 (q+1)) :
    Joint.scored k (Joint.run k D f (fun u ↦ Phase.stage J k d (A u))) =
      Joint.scored k (Joint.run k D f A) := by
  ext t
  constructor
  · rintro ⟨win,ω,b,rfl⟩
    have actual := (whole D f (lim (Derived.tags ω.1)) k J d ω b).score.mp win
    exact ⟨win,ω,b,(agree_score D f (lim _) k J d ω b actual).symm⟩
  rintro ⟨win,ω,b,rfl⟩
  exact ⟨win,ω,b,agree_score D f (lim _) k J d ω b win⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home
