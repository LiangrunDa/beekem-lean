module

public import Proofs.BeeKEM.Security.LiveSelectiveCancellation
public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredFamily
public import Proofs.BeeKEM.Security.PhaseWindowCausal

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

def Reads (use : Common.Access m) (A : Wide.Player P n m) : Prop :=
  Public.Reads (fun u c ↦ use u c = true) A

theorem targets (single : challengeCount v.log ≤ 1)
    (active : Public.Active (fun u c ↦ use u c = true) v)
    (ok : ValidMask use k v R) : ValidMask (Common.all m) k v R := by
  obtain ⟨u,c,i,on,ask,_⟩ := active
  refine ⟨fun s hit ↦ ok.1 s ?_,ok.2⟩
  obtain ⟨⟨a,d,_,see⟩,up⟩ := hit
  have key := Query.challenge.inj (unique_challenge single ask see)
  exact ⟨⟨u,c,on,by rw [key.1,key.2.1]; exact see⟩,up⟩

variable {Ω : Type} (D : Data (User m) Ω P n) (g : Transform Ω n)
    (B : Wide.Player P n m)

def Protected (q k : Nat) (use : Common.Access m) (x : Ω) : Prop :=
  ∀ i, i ≤ q+1 → ∀ y,
    let t := Public.visible ((D.derived g).game.run B k (switch i) (x,y))
    Game.Accept k true t → Common.clear q use k t = true

theorem protected_stage {lo hi : Nat} (p : Fin lo → Bits n)
    (ord : lo ≤ hi) (top : hi ≤ q+1) (one : hi-lo ≤ 1)
    (ω : Coins Ω (Bits n)) (protectedLog : Protected D g B q k use ω.1) (b : Bool) :
    let t := Public.visible
      ((D.derived g).game.run (Phase.player k hi p B) k (fun _ ↦ b) ω)
    Game.Accept k true t → Public.Active (fun u c ↦ use u c = true) t →
      possible q k t = true := by
  intro t score active
  have got := game_capture D g B k p b ord ω
  have up : boundary lo hi b ≤ q+1 := by
    cases b <;> simp only [boundary,Bool.false_eq_true,↓reduceIte] <;> omega
  obtain ⟨M,ok⟩ := Common.clear_iff.mp
    (protectedLog _ up (attach p ω).2 (got.score.mp score))
  have valid : ValidMask use k t M := got.valid.mpr (cover.of_valid lo hi ok)
  have short : challengeCount t.log ≤ 1 :=
    (budget (D.derived g).game k hi p B k (fun _ ↦ b) ω).trans one
  exact Common.clear_iff.mpr ⟨M,targets k short active valid⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Selective
