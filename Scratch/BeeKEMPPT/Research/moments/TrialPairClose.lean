import Scratch.BeeKEMPPT.Research.fresh_probability.TrialPairSupport

/-! Three separate upper bounds on the same original family suffice. -/

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired

open Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private Phase.Private.Window Levels.Family
open scoped NNReal ENNReal

variable {P : ℕ → Suite} {bits m q r h : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

abbrev Upper (q : ℕ → ℕ) (v : ℕ → ℕ → ℝ) : Prop :=
  ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
    ∀ z k, 1 ≤ k → k ≤ q z + 2 → v z k ≤ ε z

variable {u v : ℕ → ℕ → ℝ}

theorem upper_iff_window : Upper q u ↔ PPT.WindowSmall q u := by
  constructor
  · rintro ⟨ε,hε,he⟩
    refine ⟨fun z ↦ ε z, ?_, he⟩
    simpa only [ENNReal.coe_nnreal_eq] using (PPT.negligible_iff ε).mp hε
  · rintro ⟨ε,hε,he⟩
    refine ⟨fun z ↦ (ε z).toNNReal, (PPT.negligible_iff _).mpr hε, ?_⟩
    intro z k lo hi
    exact (he z k lo hi).trans (Real.le_coe_toNNReal _)

theorem Upper.mono (hu : Upper q u) (hvu : ∀ z k, 1 ≤ k → k ≤ q z + 2 → v z k ≤ u z k) :
    Upper q v := by
  obtain ⟨ε,hε,he⟩ := hu
  exact ⟨ε,hε,fun z k lo hi ↦ (hvu z k lo hi).trans (he z k lo hi)⟩

theorem Upper.add (hu : Upper q u) (hv : Upper q v) :
    Upper q (fun z k ↦ u z k + v z k) := by
  obtain ⟨ε,hε,he⟩ := hu
  obtain ⟨δ,hδ,hd⟩ := hv
  exact ⟨ε+δ,hε.add hδ,fun z k lo hi ↦ add_le_add (he z k lo hi) (hd z k lo hi)⟩

theorem upper_of_abs (hu : Upper q (fun z k ↦ |u z k|)) : Upper q u :=
  Upper.mono hu fun _ _ _ _ ↦ le_abs_self _

section Combined

variable {σ : Type} {g : ℕ → ℕ → Run P bits σ}

theorem combined_upper
    (pub : Upper q (fun z k ↦ (g z k).publicTotal))
    (priv : Upper q (fun z k ↦ (g z k).privateTotal))
    (cipher : Upper q (fun z k ↦ (g z k).cipherTotal)) :
    Upper q (fun z k ↦ (g z k).keyTotal + (g z k).cipherTotal) := by
  refine Upper.mono (Upper.add (Upper.add pub priv) cipher) ?_
  intro z k _ _
  exact le_of_eq (congrArg (· + (g z k).cipherTotal) (g z k).split_total)

/-- The negative tail of the private term is bounded by the two public terms. -/
theorem negative_private
    (pub : Upper q (fun z k ↦ (g z k).publicTotal))
    (cipher : Upper q (fun z k ↦ (g z k).cipherTotal)) :
    Upper q (fun z k ↦ -(g z k).privateTotal) := by
  refine Upper.mono (Upper.add pub cipher) ?_
  intro z k _ _
  have h₀ := (sq_nonneg _).trans (g z k).pressure_bounds
  rw [(g z k).pressure_support] at h₀
  linarith only [h₀]

theorem private_abs_iff
    (pub : Upper q (fun z k ↦ (g z k).publicTotal))
    (cipher : Upper q (fun z k ↦ (g z k).cipherTotal)) :
    Upper q (fun z k ↦ |(g z k).privateTotal|) ↔
      Upper q (fun z k ↦ (g z k).privateTotal) := by
  refine ⟨upper_of_abs, ?_⟩
  rintro ⟨ε,hε,he⟩
  obtain ⟨δ,hδ,hd⟩ := negative_private (g := g) pub cipher
  refine ⟨ε+δ,hε.add hδ,?_⟩
  intro z k lo hi
  have hp := he z k lo hi
  have hn := hd z k lo hi
  rw [Pi.add_apply,NNReal.coe_add,abs_le]
  constructor <;> linarith only [hp,hn,(ε z).coe_nonneg,(δ z).coe_nonneg]

end Combined

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

/-- The family is chosen before any of the three window bounds. -/
theorem program_three_nn (p : Inputs S W m q r) (hk : HKR S W)
    (err : Negligible S.honestError) (hh : ∀ z, 0 < h z)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (a : Machine.Program) :
    let T := Fields.Machine.tagged a (channel S W m) W q r
    ∃ A : Indexed.Family TrialRun.Memory,
      Indexed.Time TrialRun.memCode A ∧ Record.Original.ImplementsFamily S W T A ∧
      (Upper q (fun z k ↦ (original S W m q r A z k).publicTotal) →
       Upper q (fun z k ↦ (original S W m q r A z k).privateTotal) →
       Upper q (fun z k ↦ (original S W m q r A z k).cipherTotal) → FlexSecure hh S T) := by
  intro T
  obtain ⟨A,fast,ok,close⟩ := program_coupled p hk err hh room a
  exact ⟨A,fast,ok,fun pub priv cipher ↦ close
    (combined_upper (g := original S W m q r A) pub priv cipher)⟩

theorem program_three (p : Inputs S W m q r) (hk : HKR S W)
    (err : Negligible S.honestError) (hh : ∀ z, 0 < h z)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (a : Machine.Program) :
    let T := Fields.Machine.tagged a (channel S W m) W q r
    ∃ A : Indexed.Family TrialRun.Memory,
      Indexed.Time TrialRun.memCode A ∧ Record.Original.ImplementsFamily S W T A ∧
      (PPT.WindowSmall q (fun z k ↦ (original S W m q r A z k).publicTotal) →
       PPT.WindowSmall q (fun z k ↦ (original S W m q r A z k).privateTotal) →
       PPT.WindowSmall q (fun z k ↦ (original S W m q r A z k).cipherTotal) → FlexSecure hh S T) := by
  intro T
  obtain ⟨A,fast,ok,close⟩ := program_three_nn p hk err hh room a
  exact ⟨A,fast,ok,fun pub priv cipher ↦ close (upper_iff_window.mpr pub)
    (upper_iff_window.mpr priv) (upper_iff_window.mpr cipher)⟩

/-- The two supplied public bounds may depend on the uniform time proof.
The private bound is needed only for the chosen original implementation. -/
theorem program_private (p : Inputs S W m q r) (hk : HKR S W)
    (err : Negligible S.honestError) (hh : ∀ z, 0 < h z)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (a : Machine.Program)
    (pub : ∀ {A : Indexed.Family TrialRun.Memory}, Indexed.Time TrialRun.memCode A →
      Upper q (fun z k ↦ (original S W m q r A z k).publicTotal))
    (cipher : ∀ {A : Indexed.Family TrialRun.Memory}, Indexed.Time TrialRun.memCode A →
      Upper q (fun z k ↦ (original S W m q r A z k).cipherTotal)) :
    let T := Fields.Machine.tagged a (channel S W m) W q r
    ∃ A : Indexed.Family TrialRun.Memory,
      Indexed.Time TrialRun.memCode A ∧ Record.Original.ImplementsFamily S W T A ∧
      (Upper q (fun z k ↦ (original S W m q r A z k).privateTotal) → FlexSecure hh S T) := by
  intro T
  obtain ⟨A,fast,ok,close⟩ := program_three_nn p hk err hh room a
  exact ⟨A,fast,ok,fun priv ↦ close (pub fast) priv (cipher fast)⟩

/-- A uniform conditional statement with the two unproved reductions kept
as explicit arguments. The private estimate may use both implementation
and time, and may depend on the original program. -/
theorem programs_via_tests (p : Inputs S W m q r)
    (hk : HKR S W) (se : SingleCPA S W)
    (err : Negligible S.honestError) (hh : ∀ z, 0 < h z)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (pub : HKR S W → ∀ {A : Indexed.Family TrialRun.Memory}, Indexed.Time TrialRun.memCode A →
      Upper q (fun z k ↦ (original S W m q r A z k).publicTotal))
    (cipher : SingleCPA S W → ∀ {A : Indexed.Family TrialRun.Memory},
      Indexed.Time TrialRun.memCode A →
      Upper q (fun z k ↦ (original S W m q r A z k).cipherTotal))
    (priv : ∀ (a : Machine.Program) (A : Indexed.Family TrialRun.Memory),
      Indexed.Time TrialRun.memCode A →
      Record.Original.ImplementsFamily S W (Machine.tagged a (channel S W m) W q r) A →
      Upper q (fun z k ↦ (original S W m q r A z k).privateTotal)) :
    ∀ a : Machine.Program, FlexSecure hh S (Machine.tagged a (channel S W m) W q r) := by
  intro a
  obtain ⟨A,fast,ok,close⟩ := program_private p hk err hh room a (pub hk) (cipher se)
  exact close (priv a A fast ok)

#print axioms upper_iff_window
#print axioms Upper.mono
#print axioms Upper.add
#print axioms upper_of_abs
#print axioms combined_upper
#print axioms negative_private
#print axioms private_abs_iff
#print axioms program_three_nn
#print axioms program_three
#print axioms program_private
#print axioms programs_via_tests

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired
