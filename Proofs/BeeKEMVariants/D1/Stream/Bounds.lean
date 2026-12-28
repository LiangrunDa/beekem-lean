module

public import Proofs.BeeKEMVariants.D1.Stream.Game

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open scoped ENNReal
attribute [local instance] Play.Tape.space

variable (p : Inputs S W m t r) (a : Machine.Program) (z k : ℕ)
  {B : ℕ → Type} {client : D1Port.Family P bits m r B}

def ki : ℝ :=
  |probability p a z k (fun _ ↦ true) (Game.Accept k true) -
    probability p a z k (fun _ ↦ false) (Game.Accept k true)|

def advantage : ℝ :=
  (probability p a z k (fun _ ↦ true) (Game.Wins k true) +
   probability p a z k (fun _ ↦ false) (Game.Wins k false))/2

theorem ki_eq :
    (D1.game p z).ki (D1.law p z) (D1.player (q := t) (D1Port.family S W m r a) z) k =
      ki p a z k := by
  unfold Game.ki Game.outputProb ki
  exact congrArg abs (congrArg₂ (· - ·) (probability_eq p a z k _ _)
    (probability_eq p a z k _ _))

theorem advantage_eq :
    (D1.game p z).advantage (D1.law p z) (D1.player (q := t) (D1Port.family S W m r a) z) k =
      advantage p a z k := by
  unfold Game.advantage Game.success advantage
  exact congrArg (fun x : ℝ ↦ x / 2) (congrArg₂ (· + ·) (probability_eq p a z k _ _)
    (probability_eq p a z k _ _))

theorem represents (ok : D1Port.Uniform S W m t r client) :
    ∃ driver : Machine.Program, ∀ z k (w : ℕ → Bool) (E : Transcript (Fin (m z+1)) → Prop),
      (D1.law p z).real {o | E ((D1.game p z).run (D1.player (q := t) client z) k w o)} =
        probability p driver z k w E := by
  obtain ⟨driver,align⟩ := D1Port.represents ok
  refine ⟨driver,?_⟩
  intro j i w E
  have eq : D1.player (q := t) client j =
      D1.player (q := t) (D1Port.family S W m r driver) j := by
    unfold D1.player Play.adapt
    exact congrArg Play.Tape.player (funext fun u ↦ (align j u).symm)
  rw [eq]
  exact probability_eq p driver j i w E

end BeeKEMVariants.Dynamic.Stream
end
