module

public import Proofs.BeeKEM.Security.Indistinguishability
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

@[expose] public section

namespace Proofs.BeeKEM.Security.ReplayCoupling

open MeasureTheory

section Events

variable {Ξ Ω Ω' : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {ρ : Measure Ξ} {μ : Measure Ω} {ν : Measure Ω'} {f : Ξ → Ω} {g : Ξ → Ω'}
  {E : Set Ω} {F : Set Ω'}

theorem measureReal_eq_ae (hf : MeasurePreserving f ρ μ) (hg : MeasurePreserving g ρ ν)
    (he : MeasurableSet E) (hf' : MeasurableSet F)
    (same : ∀ᵐ x ∂ρ, f x ∈ E ↔ g x ∈ F) : μ.real E = ν.real F := by
  rw [← hf.measureReal_preimage he.nullMeasurableSet,
    ← hg.measureReal_preimage hf'.nullMeasurableSet]
  exact measureReal_congr same

theorem measureReal_eq (hf : MeasurePreserving f ρ μ) (hg : MeasurePreserving g ρ ν)
    (he : MeasurableSet E) (hf' : MeasurableSet F)
    (same : ∀ x, f x ∈ E ↔ g x ∈ F) : μ.real E = ν.real F :=
  measureReal_eq_ae hf hg he hf' (ae_of_all _ same)

theorem measureReal_gap_le [IsFiniteMeasure ρ] {bad : Set Ξ}
    (hf : MeasurePreserving f ρ μ) (hg : MeasurePreserving g ρ ν)
    (he : MeasurableSet E) (hf' : MeasurableSet F)
    (same : ∀ᵐ x ∂ρ, x ∉ bad → (f x ∈ E ↔ g x ∈ F)) :
    |μ.real E - ν.real F| ≤ ρ.real bad := by
  have one {P Q : Set Ξ} (ok : ∀ᵐ z ∂ρ, z ∉ bad → z ∈ P → z ∈ Q) :
      ρ.real P - ρ.real Q ≤ ρ.real bad := by
    apply sub_le_iff_le_add.mpr
    refine le_trans ?_ (measureReal_union_le bad Q)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    exact ok.mono fun _ h hp ↦ or_iff_not_imp_left.mpr fun hn ↦ h hn hp
  rw [← hf.measureReal_preimage he.nullMeasurableSet,
    ← hg.measureReal_preimage hf'.nullMeasurableSet]
  exact abs_sub_le_iff.mpr ⟨one (same.mono fun _ h hn ↦ (h hn).mp),
    one (same.mono fun _ h hn ↦ (h hn).mpr)⟩

end Events

variable {U Ω Ω' S T R : Type} {G : Game U Ω S R} {D : Game U Ω' T R}
  {κ : Nat} {w v : Nat → Bool} {ω : Ω} {ω' : Ω'} {rel : Nat → S → T → Prop}

structure Agree (t u : Transcript U) : Prop where
  dag : t.dag = u.dag
  log : t.log = u.log
  guess : t.guess = u.guess

theorem Agree.record {t u : Transcript U} {r : Request U} {a : Answer S R} {b : Answer T R}
    (h : Agree t u) (e : r.record a = r.record b) :
    Agree (t.record r a) (u.record r b) :=
  ⟨h.dag, congrArg₂ List.cons e h.log, h.guess⟩

theorem Agree.accept {t u : Transcript U} (h : Agree t u) (k : Nat) (b : Bool) :
    Game.Accept k b t ↔ Game.Accept k b u := by
  simp only [Game.Accept, h.dag, h.log, h.guess]

structure Local (G : Game U Ω S R) (D : Game U Ω' T R) (κ : Nat) (w v : Nat → Bool)
    (ω : Ω) (ω' : Ω') (rel : Nat → S → T → Prop) : Prop where
  start : rel 0 (G.init κ ω).1 (D.init κ ω').1
  initial : (G.init κ ω).2 = (D.init κ ω').2
  graph : ∀ j s t, rel j s t → G.graph s = D.graph t
  step : ∀ j s t, rel j s t → ∀ r : Request U,
    let a := G.call κ ω s r (if r.cost = 0 then none else some (w j))
    let b := D.call κ ω' t r (if r.cost = 0 then none else some (v j))
    a.reply = b.reply ∧ r.record a = r.record b ∧ rel (j + r.cost) a.state b.state

theorem Local.execute (h : Local G D κ w v ω ω' rel) {j : Nat} {s : S} {t : T}
    (st : rel j s t) (a : Strategy U R) :
    Agree (G.execute κ ω w j s a) (D.execute κ ω' v j t a) := by
  induction a generalizing j s t with
  | stop => exact ⟨h.graph _ _ _ st, rfl, rfl⟩
  | ask r next ih =>
    obtain ⟨reply, entry, states⟩ := h.step _ _ _ st r
    rw [Game.execute, Game.execute]
    apply Agree.record _ entry
    rw [reply]
    exact ih _ states

theorem Local.run (h : Local G D κ w v ω ω' rel) (A : Game.Player U R) :
    Agree (G.run A κ w ω) (D.run A κ v ω') := by
  dsimp only [Game.run]
  rw [h.initial]
  exact h.execute h.start _

def Coupled (G : Game U Ω S R) (D : Game U Ω' T R) (κ : Nat)
    (w v : Nat → Bool) (ω : Ω) (ω' : Ω') : Prop :=
  ∃ rel, Local G D κ w v ω ω' rel

theorem Coupled.run (h : Coupled G D κ w v ω ω') (A : Game.Player U R) :
    Agree (G.run A κ w ω) (D.run A κ v ω') := by
  obtain ⟨_, pair⟩ := h
  exact pair.run A

theorem Coupled.accept (h : Coupled G D κ w v ω ω') (A : Game.Player U R) (b : Bool) :
    Game.Accept κ b (G.run A κ w ω) ↔ Game.Accept κ b (D.run A κ v ω') :=
  (h.run A).accept κ b

section Probability

variable {Ξ : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {ρ : Measure Ξ} {μ : Measure Ω} {ν : Measure Ω'} {f : Ξ → Ω} {g : Ξ → Ω'}
  {A : Game.Player U R} {b : Bool}

theorem outputProb_eq_ae (hf : MeasurePreserving f ρ μ) (hg : MeasurePreserving g ρ ν)
    (left : MeasurableSet {x | Game.Accept κ b (G.run A κ w x)})
    (right : MeasurableSet {y | Game.Accept κ b (D.run A κ v y)})
    (pairs : ∀ᵐ z ∂ρ, Coupled G D κ w v (f z) (g z)) :
    G.outputProb μ A κ b w = D.outputProb ν A κ b v :=
  measureReal_eq_ae hf hg left right (pairs.mono fun _ h ↦ h.accept A b)

theorem outputProb_eq (hf : MeasurePreserving f ρ μ) (hg : MeasurePreserving g ρ ν)
    (left : MeasurableSet {x | Game.Accept κ b (G.run A κ w x)})
    (right : MeasurableSet {y | Game.Accept κ b (D.run A κ v y)})
    (pairs : ∀ z, Coupled G D κ w v (f z) (g z)) :
    G.outputProb μ A κ b w = D.outputProb ν A κ b v :=
  outputProb_eq_ae hf hg left right (ae_of_all _ pairs)

theorem ki_eq {l : Bool → Ξ → Ω} {r : Bool → Ξ → Ω'}
    (hl : ∀ bit, MeasurePreserving (l bit) ρ μ) (hr : ∀ bit, MeasurePreserving (r bit) ρ ν)
    (left : ∀ bit, MeasurableSet {x | Game.Accept κ true (G.run A κ (fun _ ↦ bit) x)})
    (right : ∀ bit, MeasurableSet {y | Game.Accept κ true (D.run A κ (fun _ ↦ bit) y)})
    (pairs : ∀ bit, ∀ᵐ z ∂ρ, Coupled G D κ (fun _ ↦ bit) (fun _ ↦ bit) (l bit z) (r bit z)) :
    G.ki μ A κ = D.ki ν A κ := by
  have eq (bit : Bool) :=
    outputProb_eq_ae (hl bit) (hr bit) (left bit) (right bit) (pairs bit)
  rw [Game.ki, Game.ki, eq true, eq false]

theorem ki_zero {g : Ξ → Ω} (hf : MeasurePreserving f ρ μ) (hg : MeasurePreserving g ρ μ)
    (meas : ∀ bit, MeasurableSet {x | Game.Accept κ true (G.run A κ (fun _ ↦ bit) x)})
    (pairs : ∀ᵐ z ∂ρ, Coupled G G κ (fun _ ↦ true) (fun _ ↦ false) (f z) (g z)) :
    G.ki μ A κ = 0 :=
  Game.ki_eq_zero_iff.mpr (outputProb_eq_ae hf hg (meas true) (meas false) pairs)

theorem ki_le_bad [IsFiniteMeasure ρ] {bad : Set Ξ} {g : Ξ → Ω}
    (hf : MeasurePreserving f ρ μ) (hg : MeasurePreserving g ρ μ)
    (meas : ∀ bit, MeasurableSet {x | Game.Accept κ true (G.run A κ (fun _ ↦ bit) x)})
    (pairs : ∀ᵐ z ∂ρ, z ∉ bad → Coupled G G κ (fun _ ↦ true) (fun _ ↦ false) (f z) (g z)) :
    G.ki μ A κ ≤ ρ.real bad :=
  measureReal_gap_le hf hg (meas true) (meas false)
    (pairs.mono fun _ h hn ↦ (h hn).accept A true)

end Probability
end Proofs.BeeKEM.Security.ReplayCoupling
