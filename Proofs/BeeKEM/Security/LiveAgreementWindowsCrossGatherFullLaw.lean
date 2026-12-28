module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherFullSecure
public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open IdealSecret SingleChallenge Wide Wide.Select Phase Phase.Private
open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune
open Phase.Learning.BatchFit.Prune.Filtered
open Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Phase.Private.Window

variable {P : Nat → Suite} {bits m q h r L : Nat → Nat} {σ : Nat → Type}
    (hh : ∀ z, 0 < h z) (S : Sampling.Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q)

namespace Adaptive.Full

open MeasureTheory Batch.Path Wide.Select.Common Oracle
open Phase.Learning.BatchFit
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {n : Nat → Nat} (m r : Nat → Nat) (S : Sampling.Setup P (fun z ↦ n z+1))
    (z k : Nat)

noncomputable def target : ℝ := if 0 < k ∧ k ≤ r z+1 then 1 / 2 else 0

theorem accept_raw {Ω : Type} {s N : Nat} {Q : Suite} (B : Data (User s) Ω Q N)
    (A : Wide.Player Q N s) (w : Nat → Bool) (ω : Coins Ω (Bits N)) :
    Game.Accept k true (B.controller.source.game.run A k w ω) ↔
    Game.Accept k true ((B.derived (fun _ _ ↦ id)).game.run A k w ω) := by
  rw [B.derived_accept,← B.controller.tree_eval k ω.1 A ω.2 w]
  have tree := B.tree_project ω.1 k A
  rw [show (fun p ↦ (id (B.rootOutput ω.1 p))) = B.rootOutput ω.1 from rfl, tree,
    Public.mapResult_eval]
  rfl

theorem raw_ideal :
    (rawGame S (tall m r) m (limit m r) (fun _ ↦ 0) z).outputProb
      (distribution S m (limit m r) (height m r) (fun _ ↦ 0) z)
      (rawActor (direct (directory m) (plain P n m r)) (limit m r) z) k true
      (fun _ ↦ false) = target r z k := by
  let μ := draws (S.S z) (m z) (limit m r z) (height m r z)
  let B := protocol S (tall m r) m (limit m r) z
  let E := {ω | Game.Accept k true
    ((B.derived (fun _ _ ↦ id)).game.run (family P n m r z) k (fun _ ↦ false) ω)}
  apply Eq.trans (b := ((uniform 0).prod (law μ (uniform (n z+1)))).real
    (Set.univ ×ˢ E))
  · apply congrArg ((uniform 0).prod (law μ (uniform (n z+1)))).real
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_prod,Set.mem_univ,true_and,rawGame,rawActor]
    rw [Private.run _ (direct (directory m) (plain P n m r)) z, Private.read_value]
    change Game.Accept k true (B.controller.source.game.run
      (rawPlayer (limit m r) (direct (directory m) (plain P n m r)) _ z)
      k (fun _ ↦ false) ω.2) ↔ _
    rw [plain_eq, accept_raw]
    rfl
  rw [measureReal_prod_prod,probReal_univ,one_mul]
  exact probability μ B (fun _ _ ↦ id) k (r z) (Live.Wave.nodup (m z))

theorem flex_ideal :
    (flexGame S (tall m r) m (limit m r) (fun _ ↦ 0) z).outputProb
      (distribution S m (limit m r) (height m r) (fun _ ↦ 0) z)
      (flexActor (Adaptive.tagged (directory m) (supplied P n m r)) z) k true
      (fun _ ↦ false) = target r z k := by
  let μ := draws (S.S z) (m z) (limit m r z) (height m r z)
  let B := protocol S (tall m r) m (limit m r) z
  let f : Transform (Draw (P z) (m z) (limit m r z) (height m r z)) (n z+1) :=
    Derived.transform (S.enc z) (S.decode z)
  let E := {ω | Game.Accept k true
    ((B.derived f).game.run (family P n m r z) k (fun _ ↦ false) ω)}
  apply Eq.trans (b := ((uniform 0).prod (law μ (uniform (n z+1)))).real
    (Set.univ ×ˢ E))
  · apply congrArg ((uniform 0).prod (law μ (uniform (n z+1)))).real
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_prod,Set.mem_univ,true_and,flexGame,flexActor]
    rw [Private.run _ (Adaptive.tagged (directory m) (supplied P n m r)) z,
      Private.read_value, SingleChallenge.Source.compiled_run]
    change Game.Accept k true ((B.derived f).game.run
      (flexPlayer (Adaptive.tagged (directory m) (supplied P n m r)) _ z _)
      k (fun _ ↦ false) ω.2) ↔ _
    rw [supplied_eq]
    rfl
  rw [measureReal_prod_prod,probReal_univ,one_mul]
  exact probability μ B f k (r z) (Live.Wave.nodup (m z))

noncomputable def rawRate :=
  (rawGame S (tall m r) m (limit m r) (fun _ ↦ 0) z).outputProb
    (distribution S m (limit m r) (height m r) (fun _ ↦ 0) z)
    (rawActor (direct (directory m) (plain P n m r)) (limit m r) z) k true
    (fun _ ↦ true)

noncomputable def flexRate :=
  (flexGame S (tall m r) m (limit m r) (fun _ ↦ 0) z).outputProb
    (distribution S m (limit m r) (height m r) (fun _ ↦ 0) z)
    (flexActor (Adaptive.tagged (directory m) (supplied P n m r)) z) k true
    (fun _ ↦ true)

theorem raw_rate
    (secure : RawSecure (tall m r) S (direct (directory m) (plain P n m r)) (limit m r)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |rawRate m r S z k - target r z k|) := by
  simpa only [UniformSmall,rawKI, Game.ki, raw_ideal,rawRate] using secure.1

theorem flex_rate
    (secure : FlexSecure (tall m r) S (Adaptive.tagged (directory m) (supplied P n m r))) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |flexRate m r S z k - target r z k|) := by
  simpa only [UniformSmall,flexKI, Game.ki, flex_ideal,flexRate] using secure.1

end Adaptive.Full

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
