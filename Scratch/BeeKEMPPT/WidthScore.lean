import Scratch.BeeKEMPPT.RootScope
import Proofs.BeeKEM.PPT.Frontier.HeightGuardMain

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.RootScope
open IdealSecret Live Live.Wide Live.Wide.Select Levels Phase.Private Phase.Private.Window
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open MeasureTheory
open scoped ENNReal
open SingleChallenge (Source.compiled_run)

variable {P : ℕ → Suite} {bits m q r h : ℕ → ℕ} {σ : ℕ → Type}
    (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (A : Phase.Private.Original P bits m σ r) (T : Tagged P bits m q σ r)

theorem schedules {n : ℕ} (zero : n = 0) (w w' : ℕ → Bool) (t : ℕ → Bits n) :
    Controller.schedule w t = Controller.schedule w' t := by
  have : Subsingleton (Bits n) := by
    subst n
    exact ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
  exact Subsingleton.elim _ _

theorem raw_events (q : ℕ → ℕ) (z k : ℕ) (zero : bits z = 0) (b : Bool)
    (w w' : ℕ → Bool) :
    {ω | Game.Accept k b ((rawGame S hh m q r z).run (rawActor A q z) k w ω)} =
      {ω | Game.Accept k b ((rawGame S hh m q r z).run (rawActor A q z) k w' ω)} := by
  ext ⟨v,x,t⟩
  simp only [Set.mem_ofPred_eq,rawGame,rawActor,Phase.Private.run,← Controller.tree_eval]
  rw [schedules zero w w' t]

theorem flex_events (z k : ℕ) (zero : bits z = 0) (b : Bool)
    (w w' : ℕ → Bool) :
    {ω | Game.Accept k b ((flexGame S hh m q r z).run (flexActor T z) k w ω)} =
      {ω | Game.Accept k b ((flexGame S hh m q r z).run (flexActor T z) k w' ω)} := by
  ext ⟨v,x,t⟩
  simp only [Set.mem_ofPred_eq,flexGame,flexActor,Phase.Private.run,
    SingleChallenge.Source.compiled_run, Data.derived_accept]
  rw [schedules zero w w' t]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem raw_zero (q : ℕ → ℕ) (z k : ℕ) (zero : bits z = 0) : rawKI S hh A q z k = 0 := by
  rw [rawKI,Game.ki,Game.outputProb,Game.outputProb,
    raw_events S hh A q z k zero true (fun _ ↦ true) (fun _ ↦ false),sub_self,abs_zero,
    ENNReal.ofReal_zero]

theorem flex_zero (z k : ℕ) (zero : bits z = 0) : flexKI S hh T z k = 0 := by
  rw [flexKI,Game.ki,Game.outputProb,Game.outputProb,
    flex_events S hh T z k zero true (fun _ ↦ true) (fun _ ↦ false),sub_self,abs_zero,
    ENNReal.ofReal_zero]

theorem positive_iff (f : ℕ → ℕ → ℝ≥0∞) (zero : ∀ z k, bits z = 0 → f z k = 0) :
    UniformSmall f ↔ ∃ ε, Negligible ε ∧ ∀ z, 0 < bits z → ∀ k, 1 ≤ k → f z k ≤ ε z := by
  constructor
  · rintro ⟨ε,h,b⟩
    exact ⟨ε,h,fun z _ k hk ↦ b z k hk⟩
  · rintro ⟨ε,h,b⟩
    refine ⟨ε,h,fun z k hk ↦ ?_⟩
    rcases Nat.eq_zero_or_pos (bits z) with hz|hz
    · rw [zero z k hz]
      exact bot_le
    exact b z hz k hk

theorem eventually_uniform (f : ℕ → ℕ → ℝ≥0∞) (zero : ∀ z k, bits z = 0 → f z k = 0)
    (h : ∀ᶠ z in Filter.atTop, bits z = 0) : UniformSmall f := by
  apply UniformSmall.iff_schedules.mpr
  intro k _ d
  obtain ⟨n,g⟩ := Filter.eventually_atTop.mp h
  refine ⟨n,fun z hz ↦ ?_⟩
  simp only [zero z (k z) (g z hz),mul_zero,zero_le]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)

include pm pq room small

theorem flex_iff : FlexSecure hh S T ↔
    ∃ ε, Negligible ε ∧ ∀ z, 0 < bits z → ∀ k, 1 ≤ k → flexKI S hh T z k ≤ ε z := by
  rw [← positive_iff _ (flex_zero S hh T)]
  refine ⟨fun s ↦ s.1,fun ki ↦ ?_⟩
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rel := HeightGuard.flex S hh T pm pq room small
  exact ⟨ki,rel,Phase.Private.flex_score S hh T ki rel⟩

theorem raw_iff : RawSecure hh S A q ↔
    ∃ ε, Negligible ε ∧ ∀ z, 0 < bits z → ∀ k, 1 ≤ k → rawKI S hh A q z k ≤ ε z := by
  rw [← positive_iff _ (raw_zero S hh A q)]
  refine ⟨fun s ↦ s.1,fun ki ↦ ?_⟩
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rel := HeightGuard.raw S hh A pm pq room small
  exact ⟨ki,rel,Phase.Private.raw_score S hh A ki rel⟩

theorem full_raw (zero : ∀ᶠ z in Filter.atTop, bits z = 0) : RawSecure hh S A q := by
  apply (raw_iff S hh A pm pq room small).mpr
  exact (positive_iff _ (raw_zero S hh A q)).mp
    (eventually_uniform _ (raw_zero S hh A q) zero)

theorem full_flex (zero : ∀ᶠ z in Filter.atTop, bits z = 0) : FlexSecure hh S T := by
  apply (flex_iff S hh T pm pq room small).mpr
  exact (positive_iff _ (flex_zero S hh T)).mp
    (eventually_uniform _ (flex_zero S hh T) zero)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.RootScope
