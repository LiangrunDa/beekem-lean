import Scratch.BeeKEMPPT.PassClosure
import Proofs.BeeKEM.PPT.Frontier.SlimFinal
import Proofs.BeeKEM.PPT.Frontier.HeightGuardMain

/-! Total variation for the three terminal reports reject, eligible zero, eligible one. -/

noncomputable section
namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.PassClosure

open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private Phase.Private.Window
open MeasureTheory
open scoped ENNReal

def variation (p₁ p₀ s₁ s₀ : ℝ) : ℝ :=
  (|p₁ - p₀| + |(s₁ - p₁) - (s₀ - p₀)| + |(1-s₁) - (1-s₀)|) / 2

theorem sandwich (p₁ p₀ s₁ s₀ : ℝ) :
    |p₁-p₀| ≤ variation p₁ p₀ s₁ s₀ ∧
    variation p₁ p₀ s₁ s₀ ≤ |p₁-p₀| + |s₁-s₀| := by
  unfold variation
  rw [show (1-s₁) - (1-s₀) = s₀-s₁ by ring, abs_sub_comm s₀,
    show (s₁-p₁) - (s₀-p₀) = (s₁-s₀)-(p₁-p₀) by ring]
  have one := abs_sub (s₁-s₀) (p₁-p₀)
  have two := abs_sub (s₁-s₀) ((s₁-s₀)-(p₁-p₀))
  rw [sub_sub_cancel] at two
  constructor <;> linarith

section
variable {U Ω Y R : Type} [MeasurableSpace Ω]

def report (G : Game U Ω Y R) (μ : Measure Ω) (A : Game.Player U R) (k : ℕ) :=
  ENNReal.ofReal (variation
    (G.outputProb μ A k true (fun _ ↦ true)) (G.outputProb μ A k true (fun _ ↦ false))
    (G.safeProb μ A k true) (G.safeProb μ A k false))

theorem report_law (G : Game U Ω Y R) (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Game.Player U R) (k : ℕ)
    (meas : ∀ b, MeasurableSet {x | Game.Accept k true (G.run A k (fun _ ↦ b) x)}) :
    report G μ A k = ENNReal.ofReal
      ((|G.outputProb μ A k true (fun _ ↦ true) - G.outputProb μ A k true (fun _ ↦ false)| +
        |G.outputProb μ A k false (fun _ ↦ true) - G.outputProb μ A k false (fun _ ↦ false)| +
        |(1-G.safeProb μ A k true) - (1-G.safeProb μ A k false)|) / 2) := by
  have eq (b : Bool) : G.safeProb μ A k b - G.outputProb μ A k true (fun _ ↦ b) =
      G.outputProb μ A k false (fun _ ↦ b) := by
    rw [Game.safeProb_eq b true (meas b), add_sub_cancel_right]
  unfold report variation
  rw [eq true, eq false]

theorem estimate (G : Game U Ω Y R) (μ : Measure Ω) (A : Game.Player U R) (k : ℕ) :
    ENNReal.ofReal (G.ki μ A k) ≤ report G μ A k ∧
      report G μ A k ≤ ENNReal.ofReal (G.ki μ A k) + gap G μ A k := by
  unfold report Game.ki gap
  exact ⟨ENNReal.ofReal_le_ofReal (sandwich _ _ _ _).1,
    (ENNReal.ofReal_le_ofReal (sandwich _ _ _ _).2).trans ENNReal.ofReal_add_le⟩

end

variable {P : ℕ → Suite} {bits m q h r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {hh : ∀ z, 0 < h z} {p : Inputs S W m q r}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

def rawReport (S : Setup P bits) (W : Wire P) (m q r : ℕ → ℕ) (hh : ∀ z, 0 < h z)
    (a : Machine.Program) (z k : ℕ) :=
  report (rawGame S hh m q r z) (distribution S m q h r z)
    (rawActor (Machine.raw a (channel S W m) r) q z) k

def flexReport (S : Setup P bits) (W : Wire P) (m q r : ℕ → ℕ) (hh : ∀ z, 0 < h z)
    (a : Machine.Program) (z k : ℕ) :=
  report (flexGame S hh m q r z) (distribution S m q h r z)
    (flexActor (Machine.tagged a (channel S W m) W q r) z) k

theorem raw_iff (p : Inputs S W m q r) :
    (∀ a : Machine.Program, UniformSmall (rawKI S hh (Machine.raw a (channel S W m) r) q)) ↔
    (∀ a, UniformSmall (rawReport S W m q r hh a)) := by
  constructor
  · intro all a
    exact ((all a).add (raw_small p a hh all)).mono fun _ _ _ ↦ (estimate _ _ _ _).2
  · intro all a
    exact (all a).mono fun _ _ _ ↦ (estimate _ _ _ _).1

theorem flex_iff (p : Inputs S W m q r) :
    (∀ a : Machine.Program,
      UniformSmall (flexKI S hh (Machine.tagged a (channel S W m) W q r))) ↔
    (∀ a, UniformSmall (flexReport S W m q r hh a)) := by
  constructor
  · intro all a
    exact ((all a).add (flex_small p a hh all)).mono fun _ _ _ ↦ (estimate _ _ _ _).2
  · intro all a
    exact (all a).mono fun _ _ _ ↦ (estimate _ _ _ _).1

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_proved (box : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (err : Negligible S.honestError) :
    ∀ a, UniformSmall (rawReport S W m q r hh a) :=
  (raw_iff p).mp fun a ↦ (Machine.raw_height box hk se out room err a).1

theorem flex_four (box : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (err : Negligible S.honestError)
    (few : ∀ᶠ z in Filter.atTop, m z = 0 ∨ q z ≤ 3) :
    ∀ a, UniformSmall (flexReport S W m q r hh a) :=
  (flex_iff p).mp fun a ↦ (Machine.secure_of_four box hk se room err few a).1

theorem flex_target (p : Inputs S W m q r)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (err : Negligible S.honestError) :
    (∀ a : Machine.Program, FlexSecure hh S (Machine.tagged a (channel S W m) W q r)) ↔
    (∀ a, UniformSmall (flexReport S W m q r hh a)) :=
  (forall_congr' fun _ ↦ HeightGuard.iff_ki room err p).trans (flex_iff p)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.PassClosure
