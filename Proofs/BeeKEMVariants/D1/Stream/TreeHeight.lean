module

public import Proofs.BeeKEMVariants.D1.Wire.EnginePrepare

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

namespace Charge
open D1Wire D1Wire.Meta ScalarTransfer.KeyLaw UniformEntry
variable {α β γ : Type} {q : Fin Q} {a : Variants.C1.Event (Fin M)}

theorem tree_height (tr : Trace Q M α β γ A) (pub : tr.Posted q a) (e : ℕ → Fin Q) :
    Engine.height (Engine.select tr q a e) ≤ Nat.clog 2 ((tr.frame q).n+2) := by
  have eq : tr.frame q = Stage.publish (tr.idx q).book q (tr.idx q).state.hist a := by
    unfold Trace.Posted at pub
    rw [Trace.frame,Index.work,pub]
  rw [eq,Stage.publish]
  dsimp only [Engine.select]
  cases src : sourceVersion (tr.idx q).book (tr.idx q).state.hist a.author with
  | none => exact Nat.zero_le _
  | some v =>
    have step (j : ℕ) (d : Change) : v.n+1 ≤ (edit q j v d).n+2 := by
      cases d <;> simp only [edit] <;> omega
    exact Nat.clog_mono_right 2 (step (tr.idx q).state.hist.rank (action (tr.idx q).state.hist v a))
end Charge

end BeeKEMVariants.Dynamic.Stream
end
