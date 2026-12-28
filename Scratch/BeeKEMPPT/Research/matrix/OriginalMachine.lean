import Scratch.BeeKEMPPT.Research.matrix.OriginalReplay
import Scratch.BeeKEMPPT.Research.global.ScalarProjection

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide PPT PPT.Frontier Product
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {m q h : ℕ} {σ : Type}
    (S : Setup P bits) (W : Wire P) (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)
    (w : Trial S z m q h) (ω : Word) (Z : Projection.Stages σ)

def Implements : Prop :=
  ∀ a : Front S z m q h,
    let r := pool S z a
    let Q := label S z a
    let state := Z.plan (z,ω,W.pk z Q,Fields.arr fun j ↦ Fields.pairCode S W z (r j))
    let plan := choose S z hh A k i w Q r
    state.2 = List.ofFn (fun j ↦ (plan.2 j).val) ∧
    ∀ (u : Back S z m q h) (y : Bits (bits z)),
      let f := pubs (line S z u)
      let p := (pair S z u.1).1
      let C := boxes S z i a u plan.2
      Z.run (z,state.1,Fields.publicCode W z f,W.pk z p,Fields.cipherCode W z C,List.ofFn y) =
        post S z hh A k i w plan.1 f p C y

variable {S W z hh A k i w ω Z}

theorem Implements.observed (ok : Implements S W z hh A k i w ω Z)
    (a : Front S z m q h) (u : Back S z m q h) (y : Bits (bits z)) :
    observedRow S z i a u
      (Projection.model S W Z z h (Wide.count m q h) ω (fun _ ↦ hh)) y =
    observedRow S z i a u (program S z hh A k i w) y := by
  obtain ⟨plan,run⟩ := ok a
  simp only [observedRow, dispatch, Projection.model, plan, Projection.positions_valid, program]
  exact congrArg (fun b ↦ if b = true then (1 : ℝ) else 0) (run u y)

theorem Implements.replay_model (ok : Implements S W z hh A k i w ω Z)
    (queries : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h) :
    Replay S z hh A k i w
      (Projection.model S W Z z h (Wide.count m q h) ω (fun _ ↦ hh)) := by
  intro a
  obtain ⟨j,bound,good⟩ := replay S z hh A k i w queries room a
  refine ⟨j,bound,fun u ↦ ⟨(good u).1,fun y ↦ ?_⟩⟩
  exact ((good u).2 y).trans (ok.observed a u y).symm

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
