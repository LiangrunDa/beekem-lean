module

public import Proofs.BeeKEM.Security.SelectLevelsDual

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Evidence

open Criterion

variable (W : Set (Evidence m q h)) (i : Slot q)

def consensus : Criterion m q h where
  accepts p := ∀ E ∈ W, p E
  yes _ proof E _ := proof E
  mono imp proof E mem := imp E (proof E mem)

theorem consensus_fits (M : Profile m q) :
    (consensus W).Fits M ↔ ∀ E ∈ W, E.Valid M := by
  constructor
  · rintro ⟨init,row⟩ E mem
    exact ⟨fun x hit ↦ init x hit E mem,fun j ↦ row j E mem⟩
  exact fun all ↦ ⟨fun x hit E mem ↦ (all E mem).1 x hit,fun j E mem ↦ (all E mem).2 j⟩

theorem joint_extensions :
    Joint W i ↔ ∀ B : Boundary m h i, ∃ c : B.Next, ∀ E ∈ W, extendAt i B.val c.val E := by
  have ready : Joint W i ↔ h ≤ (consensus W).greedy.keep i := by
    rw [Criterion.reaches_iff]
    simp only [Joint,consensus_fits]
  rw [ready,← not_lt,Criterion.blocked_iff]
  push Not
  rfl

end Evidence

namespace Groups

variable {L : Nat} (part : Partition m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

open Criterion

def avoid (t : Nat) (r : Fin L) (B : Boundary m h i) (c : B.Next) :
    Set (Fin t → Trial P n m q h) :=
  Set.pi Set.univ fun _ ↦ (failure part hh K e f k A i r (extendAt i B.val c.val))ᶜ

theorem mem_avoid {t : Nat} (r : Fin L) (B : Boundary m h i) (c : B.Next)
    (x : Fin t → Trial P n m q h) :
    x ∈ avoid part hh K e f k A i t r B c ↔
      ∀ E ∈ cluster part hh K e f k A i x r, extendAt i B.val c.val E := by
  simp only [avoid,Set.mem_pi,Set.mem_univ,forall_const,Set.mem_compl_iff]
  constructor
  · rintro ok _ ⟨j,b,hit,label,rfl⟩
    exact Classical.byContradiction fun no ↦ ok j ⟨b,hit,label,no⟩
  rintro all j ⟨b,hit,label,no⟩
  exact no (all _ ⟨j,b,hit,label,rfl⟩)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (S : Sources P Unit)

local notation "W" => Advice.width m h L i
local notation "μ" => law (draws S m q h) (uniform n)
local notation "Y" => survey part hh K e f k A i S

theorem common_extensions {t : Nat} (x : Fin t → Trial P n m q h) :
    x ∈ (Y).common t ↔ ∀ r (B : Boundary m h i),
      ∃ c : B.Next, x ∈ avoid part hh K e f k A i t r B c := by
  refine ((Y).mem_common x).trans ?_
  change (∃ a, ∀ j, x j ∈ clear part hh K e f k A i a) ↔ _
  rw [fit_iff]
  simp only [Evidence.joint_extensions,mem_avoid]

theorem avoid_rate (t : Nat) (r : Fin L) (B : Boundary m h i) (c : B.Next) :
    (Y).samples t (avoid part hh K e f k A i t r B c) =
      (1 - extensionRate part hh K e f k A i S r B c)^t := by
  change (Measure.pi (fun _ : Fin t ↦ μ)) _ = _
  rw [avoid,Measure.pi_pi]
  simp only [measure_compl (failure_measurable part hh K e f k A i r _)
    (measure_ne_top _ _),measure_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
