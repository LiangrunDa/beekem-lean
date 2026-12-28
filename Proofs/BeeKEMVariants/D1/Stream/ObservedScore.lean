module

public import Proofs.BeeKEMVariants.D1.Stream.ObservedLaw

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

namespace Augmented

open Cslib Turing.MultiTapeTM ComputableInPolyTime ScalarTransfer
open D1Wire Feedback D1Transit
variable {s l cap : ℕ → ℕ}

open Finset Classical
open scoped BigOperators ENNReal
attribute [local instance] Play.Tape.space

variable (p : Inputs S W m t r) (f : Side.Feed) (s : ℕ → ℕ) (a : Machine.Program)
  (z k : ℕ) (w : ℕ → Bool) {B : ℕ → Type} (V : Side.Family P bits m r B)

def ki : ℝ :=
  |probability p f s a z k (fun _ ↦ true) (Game.Accept k true) -
    probability p f s a z k (fun _ ↦ false) (Game.Accept k true)|

def advantage : ℝ :=
  (probability p f s a z k (fun _ ↦ true) (Game.Wins k true) +
    probability p f s a z k (fun _ ↦ false) (Game.Wins k false))/2

structure Evidence : Prop where
  same : ∀ z, Side.player V t z = Side.player (Side.machine S W m r a) t z
  law : ∀ z k (w : ℕ → Bool) (E : Transcript (Fin (m z+1)) → Prop),
    (Side.law p s z).real {o | E ((Side.game p f s z).run (Side.player V t z) k w o)} =
      probability p f s a z k w E
  security : ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k →
    ENNReal.ofReal (ki p f s a z k) ≤ ε z ∧ ENNReal.ofReal (advantage p f s a z k - 1/2) ≤ ε z ∧
    ∀ w o, ((Side.game p f s z).run (Side.player V t z) k w o).autoWin = false

theorem evidence (ok : Side.Uniform S W m t r V) (secure : Side.Secure p s f V) :
    ∃ a, Evidence p f s a V := by
  obtain ⟨a,faithful⟩ := Side.represents ok
  have same (z : ℕ) : Side.player V t z = Side.player (Side.machine S W m r a) t z := by
    unfold Side.player
    exact congrArg Play.Tape.player (funext fun u ↦ (faithful z u).symm)
  have law (z k : ℕ) (w : ℕ → Bool) (E : Transcript (Fin (m z+1)) → Prop) :
      (Side.law p s z).real {o | E ((Side.game p f s z).run (Side.player V t z) k w o)} =
        probability p f s a z k w E := by
    rw [same]
    exact law_eq p f s a z k w E
  obtain ⟨ε,negl,safe⟩ := secure
  refine ⟨a,same,law,ε,negl,?_⟩
  intro z k hk
  obtain ⟨ind,adv,auto⟩ := safe z k hk
  refine ⟨?_,?_,auto⟩
  · unfold Game.ki Game.outputProb at ind
    unfold ki
    rwa [← law,← law]
  unfold Game.advantage Game.success at adv
  unfold advantage
  rwa [← law,← law]

end Augmented

end BeeKEMVariants.Dynamic.Stream
end
