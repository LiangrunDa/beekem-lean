module

public import Proofs.BeeKEM.Security.LiveMonitorBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Monitor

open MeasureTheory

variable {U Ω S R : Type} {G : Game U Ω S R} {A : Game.Player U R}
    {B : Bool → Game.Player U R} {k : Nat}

def continued (G : Game U Ω S R) (A : Game.Player U R) (B : Bool → Game.Player U R)
    (k : Nat) (b : Bool) : Set Ω :=
  {x | (G.run (B true) k (fun _ ↦ b) x).log.length <
        (G.run A k (fun _ ↦ b) x).log.length ∧ G.Scored A k b x}

theorem Stops.sub (cut : Stops G A B k) (b : Bool) :
    {x | G.Scored (B false) k b x} ⊆ {x | G.Scored A k b x} := by
  intro x hit
  change Game.Accept _ _ _ at hit ⊢
  rcases cut b x with same | ⟨_,_,_,eq⟩
  · exact (same false) ▸ hit
  · dsimp only at eq
    rw [eq] at hit
    exact (Bool.false_ne_true hit.2).elim

theorem Stops.continued_eq (cut : Stops G A B k) (b : Bool) :
    continued G A B k b =
      {x | G.Scored A k b x} \ {x | G.Scored (B false) k b x} := by
  ext x
  simp only [continued,Set.mem_ofPred_eq,Set.mem_sdiff,Game.Scored]
  rcases cut b x with same | ⟨_,lt,_,eq⟩
  · simp [same false,same true]
  · dsimp only at lt eq
    simp [lt,eq,Game.Accept]

theorem Stops.early_eq (cut : Stops G A B k) :
    exception G A B k =
      {x | G.Scored (B true) k false x} \ {x | G.Scored (B false) k false x} := by
  ext x
  exact (cut false x).early_iff

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def signed (G : Game U Ω S R) (μ : Measure Ω) (A : Game.Player U R) (k : Nat) :=
  G.outputProb μ A k true (fun _ ↦ true) - G.outputProb μ A k true (fun _ ↦ false)

noncomputable def residual (G : Game U Ω S R) (μ : Measure Ω) (A : Game.Player U R)
    (B : Bool → Game.Player U R) (k : Nat) :=
  μ.real (continued G A B k true) - μ.real (continued G A B k false)

theorem Stops.partition (cut : Stops G A B k)
    (obs : ∀ b, MeasurableSet {x | G.Scored (B false) k b x}) :
    signed G μ A k - residual G μ A B k = signed G μ (B false) k := by
  unfold signed residual Game.outputProb
  rw [cut.continued_eq true, cut.continued_eq false, measureReal_sdiff (cut.sub true) (obs true),
    measureReal_sdiff (cut.sub false) (obs false)]
  unfold Game.Scored
  ring

theorem Stops.ideal (cut : Stops G A B k)
    (obs : MeasurableSet {x | G.Scored (B false) k false x}) :
    μ.real (exception G A B k) =
      G.outputProb μ (B true) k true (fun _ ↦ false) -
      G.outputProb μ (B false) k true (fun _ ↦ false) := by
  rw [cut.early_eq]
  apply measureReal_sdiff _ obs
  intro x hit
  rcases cut false x with same | ⟨_,_,_,eq⟩
  · change Game.Accept _ _ _ at hit ⊢
    have same' := (same true).trans (same false).symm
    dsimp only at same'
    rw [same']
    exact hit
  · change Game.Accept _ _ _ at hit
    dsimp only at eq
    rw [eq] at hit
    exact (Bool.false_ne_true hit.2).elim

end Proofs.BeeKEM.Security.Live.Monitor
