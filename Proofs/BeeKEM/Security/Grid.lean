module

public import Proofs.BeeKEM.Security.Preselect
public import Proofs.BeeKEM.Security.Payload

@[expose] public section

namespace Proofs.BeeKEM.Security

open MeasureTheory SingleChallenge IdealSecret

namespace Batch.Route

variable {Ω W : Type} {P : Suite} {n : Nat} [MeasurableSpace Ω] [MeasurableSpace W]
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] {d : Route P W} {μ : Measure Ω}
    {ν : ∀ r, Measure (Tape P W r)} {X Y : Set Ω}

def Reindexed (d : Route P W) (μ : Measure Ω) (ν : ∀ r, Measure (Tape P W r))
    (X Y : Set Ω) : Prop :=
  ∃ f g : Ω → Ω, MeasurePreserving f μ μ ∧ MeasurePreserving g μ μ ∧
    d.Presents μ ν (f ⁻¹' X) (g ⁻¹' Y)

theorem Presents.reindexed (p : d.Presents μ ν X Y) : d.Reindexed μ ν X Y :=
  ⟨id, id, MeasurePreserving.id μ, MeasurePreserving.id μ, p⟩

theorem Reindexed.path (p : d.Reindexed μ ν X Y) (x : MeasurableSet X) (y : MeasurableSet Y) :
    Averaging.Path (hkr ν) (cpa ν) d.nike d.se (d.top+1) (μ.real X) (μ.real Y) := by
  obtain ⟨f, g, hf, hg, h⟩ := p
  rw [← hf.measureReal_preimage x.nullMeasurableSet, ← hg.measureReal_preimage y.nullMeasurableSet]
  exact h.path

theorem payload (D : Payload P W n) (ρ : Measure W) (kg : Measure (Pair P))
    (dk : Measure P.DK) (enc : Measure P.Coins) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure kg] [IsProbabilityMeasure dk] [IsProbabilityMeasure enc]
    (meas : ∀ k m, MeasurableSet {t | D.context.accept k m t = true}) :
    let ν := Payload.tapes P n ρ kg dk enc
    D.route.Reindexed (ν D.count) ν (D.event true) (D.event false) :=
  ⟨id, Payload.swap, MeasurePreserving.id _, Payload.swap_preserving ρ kg dk enc n D.count,
    D.presents ρ kg dk enc meas⟩

end Batch.Route

namespace UpdateGuess

variable {U Ω S R W : Type} [DecidableEq U] {P : Suite} {n c m k i j l : Nat}
    {D : Controller U Ω S R P n} {A : Game.Player U (Controller.Reply n R)}
    [MeasurableSpace Ω] {μ : Measure (Coins Ω (Bits n))}

theorem idle (skip : ∀ᵐ ω ∂μ, label i (D.source.game.run A k (world c i true) ω) = some j →
    D.active A k (world c i true) i ω = false) :
    μ.real (event D.source A c k i j true) = μ.real (event D.source A c k i j false) := by
  rw [event_eq, event_eq]
  apply measureReal_congr
  apply skip.mono
  intro ω h
  by_cases mark : label i (D.source.game.run A k (world c i true) ω) = some j
  · have eq := Controller.inactive_eq (v := world c i false) (h mark)
      (fun a ne ↦ by simp [world, ne])
    simp only [Set.mem_ofPred_eq, eq]
  · have eq := label_independent D.source A k c i true false ω
    rw [D.source.run_eq, D.source.run_eq] at eq
    simp only [Set.mem_ofPred_eq, Observe, ← eq, mark, and_false]

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    {ν : ∀ r, Measure (Batch.Tape P W r)} {r : Batch.Rows P W}

structure Grid (D : Controller U Ω S R P n) (A : Game.Player U (Controller.Reply n R))
    (μ : Measure (Coins Ω (Bits n))) (ν : ∀ r, Measure (Batch.Tape P W r))
    (c m k : Nat) (r : Batch.Rows P W) : Prop where
  skip : ∀ i < c, ∀ j < m, r (i*m+j) = none →
    ∀ᵐ ω ∂μ, label i (D.source.game.run A k (world c i true) ω) = some j →
      D.active A k (world c i true) i ω = false
  shape : ∀ i < c, ∀ j < m, ∀ d, r (i*m+j) = some d → D.Aligned A k (world c i true) i d
  couple : ∀ i < c, ∀ j < m, ∀ d, r (i*m+j) = some d →
    d.Reindexed μ ν (event D.source A c k i j true) (event D.source A c k i j false)

namespace Grid

theorem counts (h : Grid D A μ ν c m k r) (pub : D.Publishes) (keep : D.AppendOnly)
    (budget : D.Limits A c l) (hk : 1 ≤ k) {len : P.SK → Nat}
    (equal : Batch.EqualLength r (c*m) len) :
    Batch.Legal r (c*m) len (l+1) ∧
      ∀ t < c*m, Batch.height r t ≤ Nat.clog 2 (l+2) := by
  have ok (t : Nat) (ht : t < c*m) (d : Batch.Route P W) (mem : r t = some d) :
      d.Legal len (l+1) ∧ d.top+1 ≤ Nat.clog 2 (l+2) := by
    obtain ⟨hi, hj⟩ := Averaging.grid_coords ht
    have atPair := h.shape (t / m) hi (t % m) hj d (by rwa [Averaging.grid_unpair])
    obtain ⟨ω, real⟩ := atPair.realized pub keep
    have adds := (budget k hk (world c (t/m) true) ω).2
    exact ⟨real.legal adds (equal t ht d mem), real.depth adds⟩
  refine ⟨fun t ht d mem ↦ (ok t ht d mem).1, ?_⟩
  intro t ht
  cases e : r t with
  | none => simp [Batch.height, e]
  | some d => simpa only [Batch.height, e] using (ok t ht d e).2

variable [Countable Ω] [MeasurableSingletonClass Ω]

theorem path (h : Grid D A μ ν c m k r) (hi : i < c) (hj : j < m) :
    let t := i*m+j
    Averaging.Path (Batch.hkr ν) (Batch.cpa ν) (Batch.left r t) (Batch.right r t)
      (Batch.height r t) (μ.real (event D.source A c k i j true))
        (μ.real (event D.source A c k i j false)) := by
  dsimp only
  cases e : r (i*m+j) with
  | none =>
    rw [idle (h.skip i hi j hj e), Batch.height, e]
    exact .zero _
  | some d =>
    have meas (b : Bool) : MeasurableSet (event D.source A c k i j b) :=
      D.source.measurable_compiled A c k i b (fun t ↦ Observe k i j t.trace)
    simpa only [Batch.left, Batch.right, Batch.height, e] using
      (h.couple i hi j hj d e).path (meas true) (meas false)

theorem bound [IsProbabilityMeasure μ] (h : Grid D A μ ν c m k r) (pub : D.Publishes)
    (budget : D.source.game.Budget A c l) (limit : Limit D A c m k) (hk : 1 ≤ k)
    (depth : ∀ t < c*m, Batch.height r t ≤ Nat.clog 2 (l+2)) :
    let L := Nat.clog 2 (l+2)
    D.source.game.ki μ A k ≤ 2 * ((c*m : Nat) : ℝ) * L *
      (Hybrid.gap (Averaging.uniform (Batch.hkr ν) (c*m) L (Batch.height r)) (Batch.left r) +
        Hybrid.gap (Averaging.uniform (Batch.cpa ν) (c*m) L (Batch.height r)) (Batch.right r)) := by
  rw [Game.ki, sum_eq μ pub budget limit hk]
  exact Averaging.bound_grid (fun i j ↦ μ.real (event D.source A c k i j true))
    (fun i j ↦ μ.real (event D.source A c k i j false))
    c m _ (Batch.height r) (Batch.left r) (Batch.right r) fun _ hi _ hj ↦
      ⟨depth _ (Averaging.grid_lt hi hj), h.path hi hj⟩

end Grid
end UpdateGuess
end Proofs.BeeKEM.Security
