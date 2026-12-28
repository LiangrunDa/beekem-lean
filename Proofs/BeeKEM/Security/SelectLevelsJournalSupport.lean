module

public import Proofs.BeeKEM.Security.SelectLevelsLocalCellsAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : PublicEvent m}

open Registration

variable (pm : PolyBound m) (pq : PolyBound q)

open FinalTests (accepted)
variable {s : Schedule q} {j : Ancestry.Tokens m q}

def FlexSupport (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q) (T : FlexCase P bits m q)
    (p : PublicEvent m) : Prop :=
  ∀ z b ω,
    let t := Endpoint.run
      (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
      (fun x ↦ flexPlayer T.player 0 z (Derived.tags x)) (s.win z) b ω
    Game.Accept (s.win z) true t ↔ p z (s.win z) t

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem FlexSupport.score {T : FlexCase P bits m q} (support : FlexSupport hh S s T p) (z : Nat) :
    flexEvent hh S T (accepted m) z (s.win z) = flexEvent hh S T p z (s.win z) := by
  unfold flexEvent
  apply congrArg diff
  funext b
  unfold Groups.originalRate
  congr 1
  ext ω
  exact support z b ω

theorem FlexSupport.rate {T : FlexCase P bits m q} (support : FlexSupport hh S s T p) (z : Nat) :
    flexKI S hh T.player z (s.win z) = magnitude (flexEvent hh S T p) z (s.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  unfold magnitude
  rw [← support.score]
  simp only [totalFlex,one_tape,Residual.flexTotal]
  rfl

def RawSupport (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q) (A : RawCase P bits m q)
    (p : PublicEvent m) : Prop :=
  ∀ z b ω,
    let t := Endpoint.run
      (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
      (fun _ ↦ rawPlayer q A.player 0 z) (s.win z) b ω
    Game.Accept (s.win z) true t ↔ p z (s.win z) t

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem RawSupport.score {A : RawCase P bits m q} (support : RawSupport hh S s A p) (z : Nat) :
    rawEvent hh S A (accepted m) z (s.win z) = rawEvent hh S A p z (s.win z) := by
  unfold rawEvent
  apply congrArg diff
  funext b
  unfold Groups.originalRate
  congr 1
  ext ω
  exact support z b ω

theorem RawSupport.rate {A : RawCase P bits m q} (support : RawSupport hh S s A p) (z : Nat) :
    rawKI S hh A.player q z (s.win z) = magnitude (rawEvent hh S A p) z (s.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  unfold magnitude
  rw [← support.score]
  simp only [totalRaw,one_tape,Residual.rawTotal]
  unfold rawEvent Groups.originalRate Endpoint.actual
  simp only [Data.original]
  rfl

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
