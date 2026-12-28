module

public import Proofs.BeeKEM.Security.LiveGrowingRequired

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice

open IdealSecret SingleChallenge Wide Wide.Select Wide.Select.Neighborhood

variable {P : Suite} {Ω : Type} {m n q k r : Nat}
    {a b : User m} {xs : List (User m)} {i : Wide.Slot q} {tr : Transcript (User m)}

structure Found (a b : User m) (k : Nat) (i : Wide.Slot q) (tr : Transcript (User m)) : Prop where
  direct : (choices a b q).CoversRequired k i tr
  from_prefix : (expand (through m q) 2).CoversRequired k i tr
  from_center : (expand (center m q) 1).CoversRequired k i tr
  smallest : (least tr.dag tr.log i).Timed tr.dag tr.log k (i.val+1)
  exceptions : 2 ≤ k → (Neighborhood.exceptions k i tr).card = 2

theorem History.found {j : Fin 2}
    (trace : History (lead a b j) (lead b a j) xs k r tr) (good : (a :: b :: xs).Nodup)
    (which : i.val+1 = xs.length+4 ∨ i.val+1 = xs.length+5) : Found a b k i tr := by
  have ready := trace.fixed_covered (swap good j) which
  have pre := trace.through_covered (swap good j) which
  have possible := (fixed (lead a b j) q).timed_of_required ready
  refine ⟨⟨j, trace.ready_four (swap good j) which⟩, pre, trace.center_covered (swap good j) which,
    possible, fun two ↦ ?_⟩
  have le := ((covers_prefix 2 k i tr).mp pre).2
  exact Nat.le_antisymm le ((trace.through_iff (swap good j) which two _).mp
    ((covers_prefix _ k i tr).mpr ⟨possible, le_rfl⟩))

theorem History.position (trace : History a b xs k r tr) (good : (a :: b :: xs).Nodup)
    (score : Screen.Accept k i.val (Public.visible tr)) :
    i.val+1 = xs.length+4 ∨ i.val+1 = xs.length+5 := by
  obtain ⟨u, c, hc⟩ := score.2.1
  change Query.challenge u c (i.val+1) ∈ tr.log at hc
  obtain ⟨_, _, eq⟩ := trace.shapes
  rw [eq] at hc
  exact challenge good hc

variable (D : Data (User m) Ω P n) (f : Transform Ω n) (k r : Nat) (w : Nat → Bool)
    (ω : Coins Ω (Bits n)) (good : (a :: b :: xs).Nodup)
    (pick : Decide (User m) P) (guess : Judges (User m) P n)

include good

theorem fixed_menu (judge : Live.Wave.Round.Judge (User m) P n) (i : Wide.Slot q) :
    let t := (D.derived f).game.run (Recovery.player a b xs r judge) k w ω
    Screen.Accept k i.val (Public.visible t) → (fixed a q).CoversRequired k i t := by
  intro t score
  have his := branch_history D f k r w ω good judge
  exact his.fixed_covered good (his.position good score)

theorem menus (i : Wide.Slot q) :
    let t := (D.derived f).game.run (player a b xs r pick guess) k w ω
    Screen.Accept k i.val (Public.visible t) → Found a b k i t := by
  intro t score
  have his := history D f k r w ω good pick guess
  exact his.found good (his.position (swap good _) score)

theorem menus_original (i : Wide.Slot q) :
    let t := D.controller.source.game.run (player a b xs r pick guess) k w ω
    Screen.Accept k i.val (Public.visible t) → Found a b k i t := by
  rw [← D.original]
  exact menus D Data.unchanged k r w ω good pick guess i

theorem menu_on_both (i : Wide.Slot q)
    (which : i.val+1 = xs.length+4 ∨ i.val+1 = xs.length+5) :
    let t := (D.derived f).game.run (player a b xs r pick guess) k w ω
    Found a b k i t := (history D f k r w ω good pick guess).found good which

theorem always_invited :
    let t := (D.derived f).game.run (player a b xs r pick guess) k w ω
    2 ∈ t.dag.past 3 :=
  branch_invited k D f w ω (swap good (pick (D.initial ω.1))) r (guess _)

theorem menu_tag (i : Wide.Slot q)
    (which : i.val+1 = xs.length+4 ∨ i.val+1 = xs.length+5) (two : 2 ≤ k) :
    let t := (D.derived f).game.run (player a b xs r pick guess) k w ω
    ((choices a b q).byRequired k).part i t = pick (D.initial ω.1) := by
  intro t
  let j := pick (D.initial ω.1)
  let z := ((choices a b q).byRequired k).part i t
  have ready := (choices a b q).coveredRequired
    (menu_on_both D f k r w ω good pick guess i which).direct
  have his := history D f k r w ω good pick guess
  have time : ((choices a b q).mask i z).Timed t.dag t.log k (i.val+1) := ready.2
  have skipped := his.missing_creator which time two
  change decide (lead a b j ≠ lead a b z) = false at skipped
  have same : lead a b j = lead a b z := by simpa using skipped
  have ne : a ≠ b := fun eq ↦ (List.nodup_cons.mp good).1 (by simp [eq])
  change z = j
  unfold lead at same
  split_ifs at same <;> first | contradiction | exact (ne same.symm).elim | omega

end Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice
