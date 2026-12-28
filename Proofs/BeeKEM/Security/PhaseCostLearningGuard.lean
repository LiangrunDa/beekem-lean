module

public import Proofs.BeeKEM.Security.PhaseCostGuardRates
public import Proofs.BeeKEM.Security.PhaseLearningFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Guard

open Cost (Tick)
open Wide.Select.Meter (Actor)

open IdealSecret MeasureTheory SingleChallenge Batch.Path Wide Wide.Select
open scoped ENNReal

section

variable {U : Type} {P : Suite} {n d : Nat} {a : Play U P n} {A : Player U P n}

theorem fan_pos (ok : Public.Fan a d) : 1 ≤ d := by
  induction a generalizing d with
  | stop b => exact ok
  | ask r next ih =>
    obtain ⟨_,le,_,rest⟩ := ok (.inr none)
    exact (ih _ rest).trans le

theorem prune_fan (ok : Public.Fan a d) : Public.Fan ((shape U P n).prune a) d := by
  induction a generalizing d with
  | stop b => exact ok
  | ask r next ih =>
    rw [Rule.prune]
    intro y
    obtain ⟨b,le,see,more⟩ := ok y
    refine ⟨b,le,?_,?_⟩
    · intro u c z eq answer
      subst r
      obtain ⟨s,weight,same⟩ := see u c z rfl answer
      refine ⟨s,weight,same.trans (mul_le_mul_right (measure_mono ?_) _)⟩
      exact fun _ h ↦ congrArg (shape U P n).prune h
    · dsimp only
      split
      · exact ih y more
      · exact fan_pos more

theorem branching (ok : Public.Branching A d) :
    Public.Branching ((shape U P n).filter A) d := by
  intro y
  unfold Rule.filter
  split
  · exact prune_fan (ok y)
  · exact fan_pos (ok y)

end

section

variable {P : Suite} {n m q h w k L : Nat}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    {R : Learning.Options P m q h w} {G : Data (User m) (Draw P m q h) P n}
    {f : Transform (Draw P m q h) n}
    {A : Derived.Tagged P n m q} {S : Sources P Unit} {test : Bool} {a b : ℝ}

theorem eligible (ok : Learning.Eligible R k G f A S test L a b) :
    Learning.Eligible R k G f (fun t ↦ (shape (User m) P n).filter (A t)) S test L a b := by
  have same : Common.Pack.Block.ideal k G f (fun t ↦ (shape (User m) P n).filter (A t)) =
      Common.Pack.Block.ideal k G f A := by
    funext ω
    simp only [Common.Pack.Block.ideal,(derived G f).run]
  unfold Learning.Eligible Learning.robust Learning.hit at ok ⊢
  simp only [same]
  cases test
  case true => exact ok
  simp only [Bool.false_eq_true,↓reduceIte] at ok ⊢
  rcases ok with direct | ⟨d,c,u,reads,le,cap,good⟩
  · exact .inl direct
  exact .inr ⟨d,c,u,reads.mono fun _ h ↦ branching h,le,cap,good⟩

end

open Phase.Auto (Cuts)
variable {P : Nat → Suite} {bits m q h N w p : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {J : Cuts q N} {R : Learning.Tagged P bits m q h N w}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {C : ByKey.Audit bits q N} {err : Residual.Amount}

theorem fits (ok : Learning.Fits J R hh K e S f A C p err) :
    Learning.Fits J R hh K e S f (tagged A) C p err := by
  intro z k hk
  obtain ⟨L,a,b,each,la,lb⟩ := ok z k hk
  refine ⟨L,a,b,fun d ↦ ?_,la,lb⟩
  simp only [tagged,stage]
  exact eligible (each d)

end Proofs.BeeKEM.Security.Live.Phase.Guard
