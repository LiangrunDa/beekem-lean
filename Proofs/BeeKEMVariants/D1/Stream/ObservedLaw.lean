module

public import Proofs.BeeKEMVariants.D1.Stream.Augmented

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

def probability (E : Transcript (Fin (m z+1)) → Prop) : ℝ :=
  𝔼 u : Bits (r z), 𝔼 clock : Side.Clock bits t z, 𝔼 v : Bits (s z),
    let d := observe f z (m z) (List.ofFn v) (List.ofFn u) a
    distribution d k w clock p.program z (Stage.anchorAt m z) (S.pairs z).length (t z+1)
      (fun y ↦ if E (result d y) then (1 : ℝ) else 0)

theorem exact_run (u : Bits (r z)) (g : Side.Clock bits t z) (v : Bits (s z))
    (X : Side.Supply S t m z) :
    (Side.game p f s z).run (Side.player V t z) k w (u,g,v,X) =
      (Play.external p z (Stage.anchorAt m z) X).run
        (Play.player (Side.client S W f z (List.ofFn v) (V z u)) (t z+1)) k w g := by
  rw [Side.game,Side.player,Play.Tape.run_eq (Side.session p f s z)
    (fun h ↦ h.1.idx.state.hist.dag) (fun _ _ ↦ rfl)]
  exact Side.run S W f z (List.ofFn v)
    (Play.external (Q:=t z+1) p z (Stage.anchorAt m z) X) (V z u) k g w (t z+1) rfl

theorem law_eq (E : Transcript (Fin (m z+1)) → Prop) :
    (Side.law p s z).real {o | E ((Side.game p f s z).run
      (Side.player (Side.machine S W m r a) t z) k w o)} = probability p f s a z k w E := by
  refine (Side.independent (s:=s) p z
    (fun o ↦ E ((Side.game p f s z).run
      (Side.player (Side.machine S W m r a) t z) k w o))).trans ?_
  unfold probability
  refine expect_congr rfl fun u _ ↦ expect_congr rfl fun g _ ↦ expect_congr rfl fun v _ ↦ ?_
  refine Eq.trans ?_ (transcripts k w z p (observes S W f z m r (List.ofFn v) u a)
    (Stage.anchorAt m z) g (fun v ↦ if E v then 1 else 0))
  refine expect_congr rfl fun X _ ↦ ?_
  exact congrArg (fun v ↦ if E v then (1 : ℝ) else 0)
    (exact_run p f s z k w (Side.machine S W m r a) u g v X)

end Augmented

end BeeKEMVariants.Dynamic.Stream
end
