module

public import Proofs.BeeKEMVariants.D1.Stream.Measure
public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackObserve

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open D1Wire

variable {d : Client M Word Word Word A}
    {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
    {p : Inputs S W m t r} {x : Fin M} {k : ℕ}
    {w : ℕ → Bool} {clock : Fin Q → Bits (bits z)} {u : Fin Q → ℕ → Bool}
    {X : Embedding.Draws S z (Q*(M+1))} {I : Addr Q M → Bits (bits z)}
    {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    (ok : Witness p x c d k w clock u X I) (sim : Simulates S W z c d)

def follow (s : Feedback.Log Q M) (q : Fin Q) (v : Command M) :=
  match v with
  | .inl _ => s
  | .inr r => Feedback.advance s q r

def tracking (p : Inputs S W m t r) (d : Client M Word Word Word A) (x : Fin M) (k : ℕ)
    (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool) :=
  Sampling.run (beginAt d Q x,Feedback.beginLog Q x)
    (fun q y v ↦ (sparseStep d k w clock p.program z (S.pairs z).length q y.1 v,
      follow y.2 q (d.move y.1.memory))) u

theorem follow_eq {α β γ : Type} (tr : Trace Q M α β γ A) (q : Fin Q) :
    follow (Feedback.publicLog tr q.val) q (tr.cmd q) = Feedback.publicLog tr (q.val+1) := by
  cases cmd : tr.cmd q with
  | inr r => exact Feedback.public_next tr cmd
  | inl b =>
    have idx : tr.base (q.val+1) = tr.base q.val :=
      congrArg Stage.Public.idx (Play.stop_view tr cmd)
    rw [follow,Feedback.publicLog,Feedback.publicLog,idx]
    have eq : Meta.requests tr (q.val+1) = Meta.requests tr q.val := by
      rw [Meta.requests,dite_eq_left q.isLt,cmd]
      exact List.append_nil _
    rw [eq]

include ok sim in
theorem Witness.tracks (i : ℕ) (le : i ≤ Q) :
    tracking p d x k w clock u i =
      (sampled p d x k w clock u i,Feedback.publicLog
        (Play.actual z x c X k (Play.threshold Q M false) I) i) := by
  induction i with
  | zero => rw [Feedback.public_start]; rfl
  | succ i ih =>
    let j : Fin Q := ⟨i,le⟩
    have before := ih (Nat.le_of_succ_le le)
    have cmd := (ok.prefixes j.val j.isLt.le).command sim
    unfold tracking at before ⊢
    rw [Sampling.next _ _ _ j,before]
    dsimp only
    rw [cmd,follow_eq (Play.actual z x c X k (Play.threshold Q M false) I) j]
    unfold sampled online
    rw [Sampling.next _ _ _ j]

end BeeKEMVariants.Dynamic.Stream
end
