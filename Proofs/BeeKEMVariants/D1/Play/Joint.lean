module

public import Proofs.BeeKEMVariants.D1.Play.External
public import Proofs.BeeKEMVariants.D1.Protocol.PlayTape

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Play
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster Stage Controller Replay
open Live.Wide.Select.Meter (Actor)

variable {Q M : ℕ} {P S W A : Type}
    {q : Fin Q} {s : Public Q M P W} {r : Request (Fin M)}

open IdealSecret PPT
open BeeKEMVariants.Dynamic.Embedding
open scoped BigOperators ENNReal

variable {L : ℕ → Suite} {bits m t r : ℕ → ℕ}
    {D : Live.Phase.Learning.BatchFit.Prune.Sampling.Setup L bits}
    {H : Wire L} (p : Frontier.Inputs D H m t r) (z : ℕ) (x : Fin M)
    (Q : ℕ) {Ω : Type} (C : Ω → Client M (L z).PK (L z).SK (Bits (bits z)) A)
    (k : ℕ)

def diagramAt (_ : Ω) (X : Draws D z (Q*(M+1))) := external p z x X
def strategy (i : Ω) := player (C i) Q

def arena (Ω : Type) :=
  Tape.game (diagramAt (Ω := Ω) p z x Q) (fun s ↦ s.idx.state.hist.dag)

def adapt := Tape.player (strategy z Q C)

theorem safe (w : ℕ → Bool) (o : Ω × (Fin Q → Bits (bits z)) × Draws D z (Q*(M+1))) :
    ((arena p z x Q Ω).run (adapt z Q C) k w o).autoWin = false := by
  rcases o with ⟨u,g,X⟩
  rw [arena,adapt,Tape.run_eq (diagramAt (Ω := Ω) p z x Q)
    (fun s ↦ s.idx.state.hist.dag) (fun _ _ ↦ rfl)]
  exact reliable p z x (C u) X k w g

attribute [local instance] Tape.space
variable [Fintype Ω]

open Finset

theorem probability (b : Bool) :
    (arena p z x Q Ω).outputProb (Tape.law _ _ _) (adapt z Q C) k true (fun _ ↦ b) =
    𝔼 u, rowMean D z (actor (C u) k Q x) (threshold Q M b) := by
  rw [arena,adapt,Tape.outputProb (diagramAt (Ω := Ω) p z x Q)
    (fun s ↦ s.idx.state.hist.dag) (fun _ _ ↦ rfl)]
  exact expect_congr rfl fun u _ ↦ mean p z x (C u) k b

theorem joint :
    (arena p z x Q Ω).ki (Tape.law _ _ _) (adapt z Q C) k =
      |delta D z (fun u ↦ actor (C u) k Q x)| := by
  rw [Game.ki,probability,probability,delta,expect_sub_distrib]
  rfl

theorem winning [Nonempty Ω] :
    (arena p z x Q Ω).advantage (Tape.law _ _ _) (adapt z Q C) k ≤
      1/2 + |delta D z (fun u ↦ actor (C u) k Q x)| / 2 := by
  rw [← joint p]
  exact Tape.score_le_ki (diagramAt p z x Q) (fun s ↦ s.idx.state.hist.dag)
    (fun _ _ ↦ rfl) (strategy z Q C) k
    (fun b u g X ↦ reliable p z x (C u) X k (fun _ ↦ b) g)

end BeeKEMVariants.Dynamic.Play
