module

public import Proofs.BeeKEMVariants.D1.Play.Actual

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
    (c : Client M (L z).PK (L z).SK (Bits (bits z)) A)
    (X : Draws D z (Q*(M+1))) (k : ℕ)

def external :
    Game (Fin M) (Fin Q → Bits (bits z)) (Public Q M (L z).PK (Bits (bits z)))
      (Reply M (L z).PK (L z).SK (Bits (bits z))) where
  init _ _ := (Public.init x,.ready)
  graph s := s.idx.state.hist.dag
  call limit := call (ordinary p z X limit)

theorem execution (w : ℕ → Bool) (clock : Fin Q → Bits (bits z))
    (u : Strategy (Fin M) (Reply M (L z).PK (L z).SK (Bits (bits z))))
    (n : ℕ) (s : Public Q M (L z).PK (Bits (bits z))) :
    (external p z x X).execute k clock w n s u =
      (game (ordinary p z X k) x).execute k clock w n s u := by
  induction u generalizing n s with
  | stop => rfl
  | ask req tail ih =>
    rw [Game.execute,Game.execute]
    let v := call (ordinary p z X k) clock s req (challengeBit req (w n))
    exact congrArg (fun g : Transcript (Fin M) ↦ g.record req v)
      (ih v.reply (n + req.cost) v.state)

theorem run (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) :
    (external p z x X).run (player c Q) k w clock =
      (game (ordinary p z X k) x).run (player c Q) k w clock :=
  execution p z x X k w clock ((player c Q) .ready) 0 (Public.init x)

theorem reliable (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) :
    ((external p z x X).run (player c Q) k w clock).autoWin = false :=
  (congrArg Transcript.autoWin (run p z x c X k w clock)).trans (no_fault p z x c X k w clock)

theorem mean (b : Bool) :
    (𝔼 g : Fin Q → Bits (bits z), 𝔼 Y : Draws D z (Q*(M+1)),
      score k ((external p z x Y).run (player c Q) k (fun _ ↦ b) g)) =
      rowMean D z (actor c k Q x) (threshold Q M b) := by
  simp_rw [run p z x c]
  exact total_mean p z x c k b

end BeeKEMVariants.Dynamic.Play
