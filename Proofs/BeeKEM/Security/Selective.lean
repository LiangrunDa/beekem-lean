module

public import Proofs.BeeKEM.Security.Grid

@[expose] public section

namespace Proofs.BeeKEM.Security.UpdateGuess

open MeasureTheory PlanB

structure Layout (P : Nat → Suite) (W : Nat → Type) where
  challenges : Nat → Nat
  updates : Nat → Nat
  adds : Nat → Nat
  rows : ∀ z, Nat → Batch.Rows (P z) (W z)

variable {P : Nat → Suite} {W : Nat → Type}

def Layout.blueprint (g : Layout P W) : Batch.Blueprint P W where
  challenges z := g.challenges z * g.updates z
  adds := g.adds
  rows := g.rows

variable {U : Type} [DecidableEq U] {Ω S R : Nat → Type} {bits : Nat → Nat}
  [∀ z, MeasurableSpace (Ω z)] [∀ z, MeasurableSpace (W z)]
  [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
  [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
  {D : Protocol U Ω S R P bits} {A : Family.Players U (Answers bits R)}
  {g : Layout P W} {p : Batch.Sources P W}

structure Localizes (g : Layout P W) (p : Batch.Sources P W) (D : Protocol U Ω S R P bits)
    (A : Family.Players U (Answers bits R)) : Prop where
  pc : PolyBound g.challenges
  pm : PolyBound g.updates
  pn : PolyBound g.adds
  limits : ∀ z, (D.controller z).Limits (A z) (g.challenges z) (g.adds z)
  updates : ∀ z k, 1 ≤ k → Limit (D.controller z) (A z) (g.challenges z) (g.updates z) k
  equal : ∀ z k, 1 ≤ k →
    Batch.EqualLength (g.rows z k) (g.challenges z * g.updates z) (p.length z)
  grid : ∀ z k, 1 ≤ k → Grid (D.controller z) (A z) (D.experiment.law z) (p.tapes z)
    (g.challenges z) (g.updates z) k (g.rows z k)

namespace Localizes

theorem admissible (h : Localizes g p D A) (pub : ∀ z, (D.controller z).Publishes)
    (keep : ∀ z, (D.controller z).AppendOnly) :
    Batch.HKR.Admissible g.blueprint.compile.left ∧
      Batch.CPA.Admissible p.length g.blueprint.compile.right := by
  have legal (z k : Nat) (hk : 1 ≤ k) :=
    ((h.grid z k hk).counts (pub z) (keep z) (h.limits z) hk (h.equal z k hk)).1
  have poly := h.pn.add (PolyBound.const 1)
  exact ⟨⟨_, poly, fun z k hk ↦ (legal z k hk).left_ok _⟩,
    ⟨_, poly, fun z k hk ↦ (legal z k hk).right_ok _⟩⟩

variable [∀ z, Countable (Ω z)] [∀ z, MeasurableSingletonClass (Ω z)]

theorem bound (h : Localizes g p D A) (pub : ∀ z, (D.controller z).Publishes)
    (keep : ∀ z, (D.controller z).AppendOnly) (z k : Nat) (hk : 1 ≤ k) :
    (D.experiment.game z).ki (D.experiment.law z) (A z) k ≤
      2 * ((g.challenges z * g.updates z : Nat) : ℝ) * (Nat.clog 2 (g.adds z + 2) : ℝ) *
        ((g.blueprint.compile.left z k).gap (p.nikeGame z) +
          (g.blueprint.compile.right z k).gap (p.encryptionGame z)) :=
  (h.grid z k hk).bound (pub z) (h.limits z).budget (h.updates z k hk) hk
    ((h.grid z k hk).counts (pub z) (keep z) (h.limits z) hk (h.equal z k hk)).2

end Localizes

variable [∀ z, Countable (Ω z)] [∀ z, MeasurableSingletonClass (Ω z)]

theorem secure {efficient : Family.Players U (Answers bits R) → Prop}
    {fastH : Batch.NikePrograms P W → Prop} {fastE : Batch.SePrograms P W → Prop}
    (pub : ∀ z, (D.controller z).Publishes) (keep : ∀ z, (D.controller z).AppendOnly)
    (nike : Averaging.Secure p.nikeGame (fun a ↦ fastH a ∧ Batch.HKR.Admissible a))
    (se : Averaging.Secure p.encryptionGame (fun a ↦ fastE a ∧ Batch.CPA.Admissible p.length a))
    (localize : ∀ a, efficient a → ∃ table : Layout P W,
      Localizes table p D a ∧ fastH table.blueprint.compile.left ∧ fastE table.blueprint.compile.right) :
    D.experiment.Secure efficient := by
  intro a ha
  obtain ⟨table, h, left, right⟩ := localize a ha
  have ok := h.admissible pub keep
  exact Family.of_bound (D.observable a) (h.pc.mul h.pm) h.pn (h.bound pub keep)
    (nike _ ⟨left, ok.1⟩) (se _ ⟨right, ok.2⟩)

end Proofs.BeeKEM.Security.UpdateGuess
