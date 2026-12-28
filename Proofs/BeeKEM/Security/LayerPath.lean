module

public import Proofs.BeeKEM.Security.Batch
public import Proofs.BeeKEM.Security.Averaging
public import Proofs.BeeKEM.Security.ReplayCoupling

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch

open MeasureTheory Averaging

variable {Ω W : Type} {P : Suite}

structure Route (P : Suite) (W : Type) where
  top : Nat
  forward : Nat → Context P W
  restore : Nat → Context P W

namespace Route

variable (D : Route P W)

def nike : Row (HKR P W) where
  forward j := .run ((D.forward j).nike true) false
  backward j := if j = D.top then .run ((D.forward j).nike false) true
    else .run ((D.restore j).nike true) true

def se : Row (CPA P W) where
  forward j := .run (D.forward j).se false
  backward j := if j = D.top then .idle else .run (D.restore j).se true

def Legal (len : P.SK → Nat) (limit : Nat) : Prop :=
  (∀ j ≤ D.top, (D.forward j).count ≤ limit ∧ (D.forward j).se.EqualLength len) ∧
  ∀ j < D.top, (D.restore j).count ≤ limit ∧ (D.restore j).se.EqualLength len

end Route

variable [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace P.PK]
  [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
  {μ : Measure Ω} {ν : ∀ r, Measure (Tape P W r)} {D : Context P W}
  {key : Bool} {X Y : Set Ω}

structure Represents (D : Context P W) (μ : Measure Ω) (ν : ∀ r, Measure (Tape P W r))
    (key : Bool) (X Y : Set Ω) : Prop where
  left : MeasurableSet X
  right : MeasurableSet Y
  localEvents : ∀ k m, MeasurableSet {t | D.accept k m t = true}
  couple : ∃ ρ : Measure (Ω × Tape P W D.count),
    MeasurePreserving Prod.fst ρ μ ∧ MeasurePreserving Prod.snd ρ (ν D.count) ∧
    ∀ᵐ z ∂ρ, (z.1 ∈ X ↔ D.accept true true z.2 = true) ∧
      (z.1 ∈ Y ↔ D.accept key false z.2 = true)

theorem Represents.probabilities (h : Represents D μ ν key X Y) :
    μ.real X = outcome ν D true true ∧ μ.real Y = outcome ν D key false := by
  obtain ⟨ρ, hl, hr, ae⟩ := h.couple
  exact ⟨ReplayCoupling.measureReal_eq_ae hl hr h.left (h.localEvents true true)
      (ae.mono fun _ hz ↦ hz.1),
    ReplayCoupling.measureReal_eq_ae hl hr h.right (h.localEvents key false)
      (ae.mono fun _ hz ↦ hz.2)⟩

theorem Represents.forward (h : Represents D μ ν false X Y) :
    Matches (hkr ν) (.run (D.nike true) false) (μ.real X) (outcome ν D false true) ∧
    Matches (cpa ν) (.run D.se false) (outcome ν D false true) (μ.real Y) := by
  rw [h.probabilities.1, h.probabilities.2]
  exact ⟨.run _ true false rfl rfl, .run _ true false rfl rfl⟩

theorem Represents.backward (h : Represents D μ ν false X Y) :
    Matches (cpa ν) (.run D.se true) (μ.real Y) (outcome ν D false true) ∧
    Matches (hkr ν) (.run (D.nike true) true) (outcome ν D false true) (μ.real X) := by
  rw [h.probabilities.1, h.probabilities.2]
  exact ⟨.run _ false false rfl rfl, .run _ false false rfl rfl⟩

theorem Represents.root (h : Represents D μ ν true X Y) :
    (Matches (hkr ν) (.run (D.nike true) false) (μ.real X) (outcome ν D false true) ∧
     Matches (cpa ν) (.run D.se false) (outcome ν D false true) (outcome ν D false false)) ∧
    Matches (hkr ν) (.run (D.nike false) true) (outcome ν D false false) (μ.real Y) := by
  rw [h.probabilities.1, h.probabilities.2]
  exact ⟨⟨.run _ true false rfl rfl, .run _ true false rfl rfl⟩, .run _ false false rfl rfl⟩

namespace Route

variable {d : Route P W}

def Presents (d : Route P W) (μ : Measure Ω) (ν : ∀ r, Measure (Tape P W r)) (X Y : Set Ω) :
    Prop :=
  ∃ f b : Nat → Set Ω, f 0 = X ∧ b 0 = Y ∧
    Represents (d.forward d.top) μ ν true (f d.top) (b d.top) ∧
    ∀ j < d.top, Represents (d.forward j) μ ν false (f j) (f (j+1)) ∧
      Represents (d.restore j) μ ν false (b j) (b (j+1))

theorem Presents.path (h : d.Presents μ ν X Y) :
    Path (hkr ν) (cpa ν) d.nike d.se (d.top + 1) (μ.real X) (μ.real Y) := by
  obtain ⟨f, b, rfl, rfl, root, body⟩ := h
  let F := fun j ↦ if j = d.top + 1 then outcome ν (d.forward d.top) false false
                    else μ.real (f j)
  let G := fun j ↦ outcome ν (d.forward j) false true
  let B := fun j ↦ μ.real (b j)
  let A := fun j ↦ outcome ν (d.restore j) false true
  have z : F 0 = μ.real (f 0) := by simp [F]
  rw [← z]
  refine .layers d.top F G B A ?_ ?_ ?_ ?_
  · intro j hj
    have ne : j ≠ d.top + 1 := by omega
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | eq
    · have ne' : j+1 ≠ d.top+1 := by omega
      simpa only [F, G, ne, ne', ite_false, nike, se] using (body j lt).1.forward
    · subst j
      simpa [F, G, nike, se] using root.root.1
  · simpa [F, B, nike] using root.root.2
  · simp [se]
  · intro j hj
    simpa [A, B, nike, se, hj.ne] using (body j hj).2.backward

end Route
end Proofs.BeeKEM.Security.Batch
