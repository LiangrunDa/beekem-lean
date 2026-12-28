module

public import Proofs.BeeKEM.Security.LiveGrowingMenuRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice

open MeasureTheory IdealSecret SingleChallenge Batch.Path Wide Wide.Select

variable {P : Suite} {n m q h k r L : Nat} {a b : User m} {xs : List (User m)}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] [Countable P.PK] [MeasurableSingletonClass P.PK]
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)
    (f : Transform (Draw P m q h) n) (w : Nat → Bool)
    (good : (a :: b :: xs).Nodup) (test : P.PK → Fin 2) (i : Wide.Slot q)
    (which : i.val+1 = xs.length+4 ∨ i.val+1 = xs.length+5)
    (two : 2 ≤ k) (le : k ≤ r) (mass : ∀ j, S.pairs {z | test z.1 = j} ≠ 0)

local notation "D" => generate m q h hh K e
local notation "μ" => law (draws S m q h) (uniform n)
local notation "B" => player a b xs r (inspect a test) (fun _ _ ↦ true)
local notation "run" => Game.run (Source.game (Data.derived D f)) B k w

include good which two le mass

theorem required_two (C : Menu m q L)
    (covered : ∀ᵐ ω ∂μ, Screen.Accept k i.val (run ω) → C.CoversRequired k i (run ω)) :
    2 ≤ L := by
  have branch (j : Fin 2) : ∃ ω l,
      History (lead a b j) (lead b a j) xs k r (run ω) ∧
      2 ∈ (run ω).dag.past 3 ∧ (C.mask i l).Required (run ω).dag (run ω).log ∧
      (C.mask i l).Timed (run ω).dag (run ω).log k (i.val+1) := by
    have nonzero : μ {ω | event a k (xs.length+3) j (run ω)} ≠ 0 := by
      rw [probability hh K e S f w good test (by omega) le j]
      exact mass j
    obtain ⟨ω, hit, cert⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae nonzero
      (ae_restrict_of_ae covered)
    have target : Screen.Accept k i.val (run ω) := by
      rcases which with left | right
      · rw [show i.val = xs.length+3 by omega]
        exact hit.1
      · rw [show i.val = xs.length+4 by omega]
        exact hit.2.1
    obtain ⟨l, ok⟩ := cert target
    have eq : inspect a test ((D).initial ω.1) = j :=
      (derived r (inspect a test) (fun _ _ ↦ true) D f k w ω good).2.symm.trans hit.2.2
    refine ⟨ω, l, ?_, always_invited D f k r w ω good (inspect a test) _, ok⟩
    rw [← eq]
    exact history D f k r w ω good (inspect a test) _
  obtain ⟨ω, l, left, invited, required, _⟩ := branch 0
  obtain ⟨ω', l', right, _, _, time⟩ := branch 1
  have ne := History.separate (a := a) (b := b) left good invited which right two required
    (C.active i l) time
  have diff : l ≠ l' := fun eq ↦ ne (congrArg (C.mask i) eq)
  omega

theorem required_two_original (C : Menu m q L)
    (covered : ∀ᵐ ω ∂μ, let tr := (D).controller.source.game.run B k w ω
      Screen.Accept k i.val tr → C.CoversRequired k i tr) : 2 ≤ L := by
  rw [← (D).original] at covered
  exact required_two hh K e S Data.unchanged w good test i which two le mass C covered

theorem menu_size_iff :
    (∃ C : Menu m q L, ∀ᵐ ω ∂μ, Screen.Accept k i.val (run ω) → C.CoversRequired k i (run ω)) ↔
      2 ≤ L := by
  constructor
  · rintro ⟨C, ok⟩
    exact required_two hh K e S f w good test i which two le mass C ok
  · intro high
    let index := fun l : Fin L ↦ if small : l.val < 2 then (⟨l.val,small⟩ : Fin 2) else 0
    let C : Menu m q L := ⟨fun j l ↦ (choices a b q).mask j (index l),
      fun j l ↦ (choices a b q).active j (index l), ⟨0, by omega⟩⟩
    refine ⟨C, ae_of_all _ fun ω _ ↦ ?_⟩
    obtain ⟨j, ok⟩ := (menu_on_both D f k r w ω good (inspect a test)
      (fun _ _ ↦ true) i which).direct
    refine ⟨Fin.castLE high j, ?_⟩
    change ((choices a b q).mask i (index (Fin.castLE high j))).Required _ _ ∧
      ((choices a b q).mask i (index (Fin.castLE high j))).Timed _ _ _ _
    have eq : index (Fin.castLE high j) = j := by simp only [index, Fin.val_castLE, dite_eq_left j.isLt]
    rw [eq]
    exact ok

theorem menu_size_original_iff :
    (∃ C : Menu m q L, ∀ᵐ ω ∂μ, let tr := (D).controller.source.game.run B k w ω
      Screen.Accept k i.val tr → C.CoversRequired k i tr) ↔ 2 ≤ L := by
  rw [← (D).original]
  exact menu_size_iff hh K e S Data.unchanged w good test i which two le mass

end Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice
