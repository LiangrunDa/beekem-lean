module

public import Proofs.BeeKEMVariants.D1.Stream.Law

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open Finset Classical
open scoped BigOperators ENNReal

attribute [local instance] Play.Tape.space

variable (p : Inputs S W m t r) (a : Machine.Program) (z k : ℕ)

def probability (w : ℕ → Bool) (E : Transcript (Fin (m z+1)) → Prop) : ℝ :=
  𝔼 u : Bits (r z), 𝔼 clock : Fin (t z+1) → Bits (bits z),
    let d := program a z (m z) (List.ofFn u)
    distribution d k w clock p.program z (Stage.anchorAt m z) (S.pairs z).length (t z+1)
      (fun y ↦ if E (result d y) then (1 : ℝ) else 0)

theorem actual_run (w : ℕ → Bool) (u : Bits (r z)) (clock : Fin (t z+1) → Bits (bits z))
    (X : Embedding.Draws S z (D1Bounds.B t m z)) :
    (D1.game p z).run (D1.player (q := t) (D1Port.family S W m r a) z) k w (u,clock,X) =
      (Play.external p z (Stage.anchorAt m z) X).run
        (Play.player (D1Port.client S W a z (m z) (List.ofFn u)) (t z+1)) k w clock :=
  Play.Tape.run_eq (Play.diagramAt (Ω := Bits (r z)) p z (Stage.anchorAt m z) (D1Bounds.Q t z))
    (fun s ↦ s.idx.state.hist.dag) (fun _ _ ↦ rfl)
    (Play.strategy z (D1Bounds.Q t z) (D1Port.family S W m r a z)) k w u clock X

theorem probability_eq (w : ℕ → Bool) (E : Transcript (Fin (m z+1)) → Prop) :
    (D1.law p z).real {o | E ((D1.game p z).run
      (D1.player (q := t) (D1Port.family S W m r a) z) k w o)} =
      probability p a z k w E := by
  refine (Play.Tape.law_mean (X := Bits (r z)) (Z := Fin (D1Bounds.Q t z) → Bits (bits z))
    (Y := Embedding.Draws S z (D1Bounds.B t m z))
    (fun u g X ↦ E ((D1.game p z).run
      (D1.player (q := t) (D1Port.family S W m r a) z) k w (u,g,X)))).trans ?_
  unfold probability
  refine expect_congr rfl fun u _ ↦ expect_congr rfl fun g _ ↦ ?_
  refine Eq.trans ?_ (transcripts k w z p (simulates S W z a (m z) (List.ofFn u)) (Stage.anchorAt m z) g
    (fun v ↦ if E v then 1 else 0))
  refine expect_congr rfl fun X _ ↦ ?_
  exact congrArg (fun v ↦ if E v then (1 : ℝ) else 0) (actual_run p a z k w u g X)

end BeeKEMVariants.Dynamic.Stream
end
