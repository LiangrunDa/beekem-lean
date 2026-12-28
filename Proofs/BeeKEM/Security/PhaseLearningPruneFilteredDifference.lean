module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredSelective
public import Proofs.BeeKEM.Security.PhaseExchange

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Selective

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Profile Feature Online)
open HeldOut (Trace)
open Pack.Keyed (Policy)
variable {P : Suite} {m q h n B W w t k : Nat}
variable (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)

variable {use : Common.Access m} {v : Trace m} {R : Mask m q}

theorem reduce (single : challengeCount v.log ≤ 1)
    (active : Public.Active (fun u c ↦ use u c = true) v) :
    possible q k v = true ↔ Common.clear q use k v = true := by
  rw [possible,Common.clear_iff,Common.clear_iff]
  refine exists_congr fun M ↦ ⟨fun ok ↦ ⟨fun i hit ↦ ok.1 i ?_,ok.2⟩,
    targets k single active⟩
  obtain ⟨⟨a,c,_,ask⟩,up⟩ := hit
  exact ⟨⟨a,c,rfl,ask⟩,up⟩

variable {Ω : Type} (D : Data (User m) Ω P n) (g : Transform Ω n)
    (B : Ω → Wide.Player P n m) (U : Ω → Common.Access m)

def issue (q k lo hi : Nat) (use : Common.Access m) (v : Trace m) : Prop :=
  Game.Accept k true v ∧ ¬∃ M : Mask m q, Phase.cover lo hi use k v M

def endpoint (q k lo hi : Nat) (b : Bool) : Set (Coins Ω (Bits n)) :=
  Public.selected D g B k (fun x ↦ issue q k lo hi (U x)) (switch (boundary lo hi b))

theorem capture (q k hi : Nat) {lo : Nat} (p : Fin lo → Bits n)
    (ord : lo ≤ hi) (b : Bool) :
    Public.selected D g (fun x ↦ Phase.player k hi p (B x)) k
      (fun x ↦ Residual.outside (Common.clear q (U x) k) k) (fun _ ↦ b) =
      attach p ⁻¹' endpoint D g B U q k lo hi b := by
  ext ω
  let v := (D.derived g).game.run (B ω.1) k (switch (boundary lo hi b)) (attach p ω)
  let y := (D.derived g).game.run (Phase.player k hi p (B ω.1)) k (fun _ ↦ b) ω
  have got : Captures lo hi 0 k [] v y := game_capture D g _ k p b ord ω
  change (Game.Accept k true y ∧ Common.clear q (U ω.1) k y = false) ↔
    Game.Accept k true v ∧ ¬∃ M : Mask m q, Phase.cover lo hi (U ω.1) k v M
  rw [got.score,← Bool.not_eq_true,Common.clear_iff]
  exact and_congr_right fun _ ↦ not_congr (exists_congr fun _ ↦ got.valid)

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem difference (q k hi : Nat) {lo : Nat} (p : Fin lo → Bits n)
    (ord : lo ≤ hi) (one : hi-lo ≤ 1)
    (reads : ∀ x, Reads (U x) (Phase.player k hi p (B x))) :
    diff (Residual.rate (possible q k) D g (fun x ↦ Phase.player k hi p (B x)) k μ) =
      diff fun b ↦ (law μ (uniform n)).real (attach p ⁻¹' endpoint D g B U q k lo hi b) := by
  let Y := fun x ↦ Phase.player k hi p (B x)
  let use := fun x u c ↦ U x u c = true
  let f : Ω → Trace m → Prop := fun (_ : Ω) ↦ Residual.outside (possible q k) k
  let h := fun x ↦ Residual.outside (Common.clear q (U x) k) k
  simp_rw [← capture D g B U q k hi p ord]
  change diff (fun b ↦ (law μ (uniform n)).real (Public.selected D g Y k f (fun _ ↦ b))) =
    diff (fun b ↦ (law μ (uniform n)).real (Public.selected D g Y k h (fun _ ↦ b)))
  have read : ∀ x, Public.Reads (use x) (Y x) := reads
  rw [Public.active_diff D g Y k f μ read,Public.active_diff D g Y k h μ read]
  apply congrArg diff
  funext b
  apply congrArg (Measure.real _)
  ext ω
  let t := Public.visible ((D.derived g).game.run (Y ω.1) k (fun _ ↦ b) ω)
  change (f ω.1 t ∧ Public.Active (use ω.1) t) ↔ h ω.1 t ∧ Public.Active (use ω.1) t
  apply and_congr_left
  intro active
  have count : challengeCount t.log ≤ 1 :=
    (budget (D.derived g).game k hi p (B ω.1) k (fun _ ↦ b) ω).trans one
  dsimp only [f,h,Residual.outside]
  rw [← Bool.not_eq_true,← Bool.not_eq_true,reduce (q := q) (use := U ω.1) k count active]

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Selective
