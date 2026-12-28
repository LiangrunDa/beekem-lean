module

public import Proofs.BeeKEMVariants.D1.Operation.Aligned
public import Proofs.BeeKEMVariants.D1.History.Correct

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

structure Realizes (out : Transcript (Fin M)) (I : Addr Q M → Bits (bits z)) : Prop where
  clocked : Follows (actual z x c X k (threshold Q M false) I)
    (ordinary p z X k).judge w clock 0
  result : Result (actual z x c X k (threshold Q M false) I) 0 out
  correct : ∀ j ≤ Q, D1Correct.Correct p z k (Recover.lane D z X)
    (view (actual z x c X k (threshold Q M false) I) j)

theorem realizes :
    ∃ I, Realizes p z x c X k w clock ((external p z x X).run (player c Q) k w clock) I := by
  let e := ordinary p z X k
  let u := player c Q
  obtain ⟨I,ok,_⟩ := same_choices (at_start e x (u .ready)).1
    (supply e w clock) (fun i ↦ (e.d i).1.word)
  let tr := actual z x c X k (threshold Q M false) I
  have ofr : offer tr = I ∘ Prod.fst := supplied p z x c X k false I
  have start : view tr 0 = Public.init x := by rw [view,tr.start]; rfl
  have st : state tr 0 = c.init := by rw [state,tr.start]; rfl
  have path : Along (offer tr) (supply e w clock) (root e x u) := by
    rw [ofr]
    exact ok
  refine ⟨I,?_,?_,?_⟩
  · refine follows_of_aligned tr e.judge w clock 0 Q (Nat.zero_add Q) ?_ ?_
    · rw [start]; rfl
    unfold Aligned
    rw [start,st]
    exact path
  · rw [run p z x c X k]
    change Result tr 0 ((game e x).run u e.k w clock)
    rw [root_eq,← path.agree]
    exact record tr e.judge (valid_actual p z x c X k (threshold Q M false) I)
  · intro j le
    exact D1Correct.correctness p tr (X := X) rfl rfl j le

end BeeKEMVariants.Dynamic.Play
end
