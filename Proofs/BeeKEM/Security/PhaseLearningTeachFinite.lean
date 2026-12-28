module

public import Proofs.BeeKEM.Security.PhaseLearningTeachRegular

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open HeldOut (Trace)
open Pack (Profile)
open Pack.Block (ideal)

variable {P : Suite} {m q h k n w t B : Nat}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (S : Sources P Unit)

variable (Y : Fin w → Trace m) (V : Nat → Profile P m q h B)
local notation "μ" => draws S m q h
local notation "ν" => law μ (uniform n)
local notation "τ" => ideal k G f A
local notation "Ω" => Coins (Draw P m q h) (Bits n)

open Lottery.AddressSampler (finite)

variable {W Q : Nat}
    (C : Plan m q B W) (R : Seed n w Q → Trace m)
    (keys : KeysUsed m q B W) (I : Set (Seed n w Q))

def Checked : Prop :=
  ∀ i ∈ I, ∀ j, (ticket n w Q i).1 = (ticket n w Q j).1 →
    Game.Accept k true (R j) → C.Transfers keys (R i) (R j) (R '' I) k

variable {k G f A S C R keys I} {X : Fin w → Draw P m q h}

omit [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] in
theorem reply_index (lim : ∀ u, Game.QueryBound (A u) Q)
    (i : Seed n w Q) (y : Nat → Bits n) :
    ∃ j : Seed n w Q, (ticket n w Q i).1 = (ticket n w Q j).1 ∧
      τ ((sample X i).1,y) = τ (sample X j) := by
  let z := fun a : Fin Q ↦ y a.val
  refine ⟨(ticket n w Q).symm ((ticket n w Q i).1,z),?_,?_⟩
  · rw [Equiv.apply_symm_apply]
  simp only [sample,Equiv.apply_symm_apply]
  apply ideal_prefix k G f A lim
  exact ⟨rfl,fun j hj ↦ (cat_before z (fun _ _ ↦ false) ⟨j,hj⟩).symm⟩

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem Checked.regular (src : MeasurePreserving X (finite (Fin w)) μ)
    (lim : ∀ u, Game.QueryBound (A u) Q)
    (ok : Checked k C (τ ∘ (sample (Q := Q) X)) keys I) :
    Regular k G f A S C keys.card ((finite (Seed n w Q)).real Iᶜ) := by
  let Y := sample (n := n) (Q := Q) X
  let H := fun ω : Ω ↦ (ω.1,τ ω)
  let E := (H ∘ Y) '' I
  let bad := H ⁻¹' Eᶜ
  have same : SameLaw μ H (H ∘ Y) :=
    same_law src H fun x y h ↦ Prod.ext h.1 (ideal_prefix k G f A lim x y h)
  refine ⟨keys,(τ ∘ Y) '' I,bad,le_rfl,?_,?_⟩
  · rw [show bad = H ⁻¹' Eᶜ from rfl,same]
    exact measureReal_mono fun i miss good ↦ miss ⟨i,good,rfl⟩
  refine Filter.Eventually.of_forall fun ω good ↦ ?_
  obtain ⟨i,hi,e⟩ := not_not.mp (show ¬ H ω ∉ E from good)
  have left : (Y i).1 = ω.1 := (Prod.mk.inj e).1
  have right : τ (Y i) = τ ω := (Prod.mk.inj e).2
  refine ⟨⟨i,hi,right⟩,?_⟩
  intro y
  obtain ⟨j,eq,act⟩ := reply_index (k := k) (G := G) (f := f) (X := X) lim i y
  rw [← left,act,← right]
  exact ok i hi j eq

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach
