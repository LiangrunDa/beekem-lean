module

public import Proofs.BeeKEMVariants.D1.Operation.Prefix

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Play
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster Stage Controller Replay
open Live.Wide.Select.Meter (Actor)
open Preload

variable {Q M : ℕ} {P S W A : Type}
    {q : Fin Q} {s : Public Q M P W} {r : Request (Fin M)}

open IdealSecret PPT
open BeeKEMVariants.Dynamic.Embedding

variable {L : ℕ → Suite} {bits m t r : ℕ → ℕ}
    {D : Live.Phase.Learning.BatchFit.Prune.Sampling.Setup L bits}
    {H : Wire L} (p : Frontier.Inputs D H m t r) (z : ℕ) (x : Fin M)
    (c : Client M (L z).PK (L z).SK (Bits (bits z)) A)
    (X : Draws D z (Q*(M+1))) (k : ℕ)
    (w : ℕ → Bool) (clock : Fin Q → Bits (bits z))

def station (n : ℕ) := prefixRun (ordinary p z X k) x c w clock n

theorem direct :
    ∀ n ≤ Q, D1Correct.Correct p z k (Recover.lane D z X) (station p z x c X k w clock n).1 := by
  obtain ⟨I,sim⟩ := realizes p z x c X k w clock
  intro n le
  let tr := actual z x c X k (threshold Q M false) I
  have eq := follows_prefix tr (ordinary p z X k).judge sim.clocked n le
  exact (congrArg (fun s ↦ D1Correct.Correct p z k (Recover.lane D z X) s)
    (congrArg Prod.fst eq)).mpr (sim.correct n le)

def observed (a : Public Q M P W × A) (c : Client M P S W A) : Transcript (Fin M) :=
  ⟨a.1.idx.state.hist.dag,a.1.idx.state.log,(c.move a.2).elim id (fun _ ↦ false),false⟩

theorem output_eq :
    (external p z x X).run (player c Q) k w clock =
      observed (station p z x c X k w clock Q) c := by
  obtain ⟨I,sim⟩ := realizes p z x c X k w clock
  let tr := actual z x c X k (threshold Q M false) I
  have eq : station p z x c X k w clock Q = (view tr Q,state tr Q) :=
    follows_prefix tr (ordinary p z X k).judge sim.clocked _ le_rfl
  have empty : (view tr 0).idx.state.log = [] := by rw [view,tr.start]; rfl
  obtain ⟨events,dag,guess,safe⟩ := sim.result
  change (view tr 0).idx.state.log ++ _ = (view tr Q).idx.state.log at events
  rw [empty,List.nil_append] at events
  rw [eq]
  generalize (external p z x X).run (player c Q) k w clock = report at events dag guess safe ⊢
  cases report
  dsimp only at events dag guess safe
  rw [events,dag,guess,safe]
  rfl

end BeeKEMVariants.Dynamic.Play
end
