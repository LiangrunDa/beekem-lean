module

public import Proofs.BeeKEM.Security.PhaseGame
public import Proofs.BeeKEM.Security.PhaseTelescope
public import Proofs.BeeKEM.Security.WideExportFresh
public import Proofs.BeeKEM.Security.RawIdentity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {U Ω : Type} {P : Suite} {n k lo hi : Nat}

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n)
  (B : Ω → Player U P n) (k : Nat)

def mixed (i : Nat) : Set (Coins Ω (Bits n)) :=
  {ω | Game.Accept k true ((D.derived f).game.run (B ω.1) k (switch i) ω)}

theorem first : mixed D f B k 0 = D.derivedEvent f B k true := by
  unfold mixed
  rw [show switch 0 = fun _ ↦ true by funext j; simp [switch]]
  rfl

theorem last (i : Nat)
    (lim : ∀ x, (D.derived f).game.HybridBudget (B x) k i) :
    mixed D f B k i = D.derivedEvent f B k false := by
  ext ω
  have end_eq : ∀ j < i, switch i j = false := fun j h ↦ by simp [switch, Nat.not_le.mpr h]
  simp only [mixed, Data.derivedEvent, Set.mem_ofPred_eq]
  rw [(D.derived f).game.run_congr (lim ω.1) (v := fun _ ↦ false) end_eq]

theorem transfer (p : Fin lo → Bits n) (b : Bool) (ord : lo ≤ hi) :
    D.derivedEvent f (fun x ↦ player k hi p (B x)) k b =
      attach p ⁻¹' mixed D f B k (boundary lo hi b) := by
  ext ω
  exact game_score D f (B ω.1) k p b ord ω

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]

theorem measurable_mixed (i : Nat) : MeasurableSet (mixed D f B k i) := by
  apply FreshTape.sections
  intro x
  exact ((D.derived f).measurable_accept (B x) k (switch i) true).preimage
    (measurable_const.prodMk measurable_id)

variable (μ : Measure Ω)

noncomputable def gap : ℝ :=
  |(law μ (uniform n)).real (D.derivedEvent f B k true) -
    (law μ (uniform n)).real (D.derivedEvent f B k false)|

theorem select [IsFiniteMeasure μ] (N : Nat) (hN : 0 < N) (u : Nat → Nat)
    (start : u 0 = 0) (mono : Monotone u)
    (lim : ∀ x, (D.derived f).game.HybridBudget (B x) k (u N)) :
    ∃ i : Fin N, ∃ p : Fin (u i.val) → Bits n,
      gap D f B k μ ≤ (N : ℝ) *
        gap D f (fun x ↦ player k (u (i.val+1)) p (B x)) k μ := by
  obtain ⟨i,p,h⟩ := select_prefix μ n N hN u (mixed D f B k) (measurable_mixed D f B k)
  refine ⟨i,p,?_⟩
  have step := mono (Nat.le_succ i.val)
  rw [start, first, last D f B k _ lim] at h
  rw [gap, gap, transfer D f B k p true step, transfer D f B k p false step]
  exact h

end Proofs.BeeKEM.Security.Live.Phase
