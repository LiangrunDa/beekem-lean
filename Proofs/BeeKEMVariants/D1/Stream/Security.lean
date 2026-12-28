module

public import Proofs.BeeKEMVariants.D1.Stream.Bounds
public import Proofs.BeeKEMVariants.D1.Simulation.RequirementsReady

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

variable (p : Inputs S W m t r) (a : Machine.Program)

def Secure : Prop :=
  ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k →
    ENNReal.ofReal (ki p a z k) ≤ ε z ∧
    ENNReal.ofReal (advantage p a z k - 1/2) ≤ ε z

theorem transfer (ok : Requirements.Conforms p (D1Port.family S W m r a)) : Secure p a := by
  obtain ⟨ε,small,le⟩ := ok
  refine ⟨ε,small,fun z k hk ↦ ?_⟩
  rw [← ki_eq,← advantage_eq]
  exact ⟨(le z k hk).1,(le z k hk).2.1⟩

theorem word_security
    (secure : Requirements.WordHKR (fun z ↦ (S.pairs z).length) bits
      p.program.pair p.program.share) : Secure p a :=
  transfer p a (Requirements.word_game p secure (D1Port.family_uniform _ _ _ p.size.members))

theorem source_security {L : ℕ → ℕ} (d : Requirements.Source L bits)
    (hm : Requirements.Source.Fast m) (ht : Requirements.Source.Fast t)
    (hr : Requirements.Source.Fast r)
    (secure : Requirements.WordHKR L bits d.gen d.derive) :
    Secure (d.inputs hm ht hr) a :=
  transfer _ a (d.machine hm ht hr secure a)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem security (h : HKR S W) : Secure p a :=
  transfer p a (D1.security p _ h (D1Port.family_uniform _ _ _ p.size.members))

theorem uniform {B : ℕ → Type} {client : D1Port.Family P bits m r B}
    (h : HKR S W) (ok : D1Port.Uniform S W m t r client) :
    ∃ driver, Secure p driver ∧ ∀ z k (w : ℕ → Bool) (E : Transcript (Fin (m z+1)) → Prop),
      (D1.law p z).real {o | E ((D1.game p z).run (D1.player (q := t) client z) k w o)} =
        probability p driver z k w E := by
  obtain ⟨driver,eq⟩ := represents p ok
  exact ⟨driver,security p driver h,eq⟩

end BeeKEMVariants.Dynamic.Stream
end
