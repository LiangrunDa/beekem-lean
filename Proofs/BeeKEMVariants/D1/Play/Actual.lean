module

public import Proofs.BeeKEMVariants.D1.Play.Result
public import Proofs.BeeKEMVariants.D1.Embedding.Hybrid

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

def ordinary : Setup Q M (L z).PK (L z).SK (Bits (bits z)) :=
  let d := Recover.lane D z X
  ⟨k,primitive D z,d,Recover.bad p z k d⟩

def threshold (Q M : ℕ) (side : Bool) := if side then Q*(M+1) else 0

def actual (t : ℕ) (I : Addr Q M → Bits (bits z)) :
    Trace Q M (L z).PK (L z).SK (Bits (bits z)) A :=
  ⟨c,x,k,primitive D z,t,I,Recover.lane D z X⟩

theorem valid_actual (t : ℕ) (I : Addr Q M → Bits (bits z)) :
    Good (actual z x c X k t I) (ordinary p z X k).judge := by
  intro n le
  exact Recover.bad_false p (actual z x c X k t I) (X := X) rfl rfl n le

theorem supplied (b : Bool) (I : Addr Q M → Bits (bits z)) :
    offer (actual z x c X k (threshold Q M b) I) =
      inputWord (ordinary p z X k) b I ∘ Prod.fst := by
  funext j
  cases b
  · simp [offer,actual,threshold,Trace.coin,inputWord]
  · simp [offer,actual,threshold,Trace.coin,inputWord,not_le.mpr j.1.isLt,ordinary]

theorem on_tape (b : Bool) (I : Addr Q M → Bits (bits z)) :
    (root (ordinary p z X k) x (player c Q)).run
      (inputWord (ordinary p z X k) b I ∘ Prod.fst) =
      report (actual z x c X k (threshold Q M b) I) (ordinary p z X k).judge := by
  rw [← supplied p z x c X k b I]
  rfl

theorem no_fault (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) :
    ((game (ordinary p z X k) x).run (player c Q) k w clock).autoWin = false := by
  obtain ⟨I,h⟩ := supported (ordinary p z X k) x (player c Q) w clock
  change ((game (ordinary p z X k) x).run (player c Q) (ordinary p z X k).k w clock).autoWin = _
  rw [h]
  change ((root (ordinary p z X k) x (player c Q)).run
    (inputWord (ordinary p z X k) false I ∘ Prod.fst)).autoWin = _
  rw [on_tape p z x c X k false]
  exact (record _ _ (valid_actual p z x c X k (threshold Q M false) I)).safe

open Finset Classical

def score (k : ℕ) (R : Transcript (Fin M)) : ℝ :=
  if Game.Accept k true R then 1 else 0

theorem fixed_mean (b : Bool) :
    (𝔼 g : Fin Q → Bits (bits z),
      score k ((game (ordinary p z X k) x).run (player c Q) k (fun _ ↦ b) g)) =
    𝔼 I : Addr Q M → Bits (bits z),
      Vault.verdict (actor c k Q x) (threshold Q M b) I (primitive D z) (Recover.lane D z X) := by
  refine (law (ordinary p z X k) x (player c Q) b (score k)).trans ?_
  refine expect_congr rfl fun I _ ↦ ?_
  rw [on_tape p z x c X k]
  exact verdict _ _ (valid_actual p z x c X k (threshold Q M b) I)

theorem total_mean (b : Bool) :
    (𝔼 g : Fin Q → Bits (bits z), 𝔼 Y : Draws D z (Q*(M+1)),
      score k ((game (ordinary p z Y k) x).run (player c Q) k (fun _ ↦ b) g)) =
      rowMean D z (actor c k Q x) (threshold Q M b) := by
  rw [expect_comm]
  simp_rw [fixed_mean p z x c]
  exact expect_comm _ _ _

end BeeKEMVariants.Dynamic.Play
