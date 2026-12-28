module

public import Proofs.BeeKEM.Security.CommonIntervalClipStore
public import Proofs.BeeKEM.Security.CommonAutoFanFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {P : Nat → Suite} {X I : Nat → Type} {bits m q h w a L d : Nat → Nat}

structure Covers (U : Scheme P X I bits m q w) (a : Nat → Nat)
    (V : Scheme P X I bits m q L) : Prop where
  mark : U.initial = V.initial
  watch : U.look = V.look
  hit : ∀ z k, Sufficient (abundant (U.menu z k) (a z) k (all (m z))) k
    (V.menu z k) (all (m z))

theorem Covers.lift {U : Basic P X bits m q w} {V : Basic P X bits m q L}
    (ok : Covers U a V) : Covers (Auto.lift U) a (Auto.lift V) :=
  ⟨by simp only [Auto.lift, ok.mark], by simp only [Auto.lift,ok.watch],ok.hit⟩

theorem Covers.reduce {U : Scheme P X I bits m q w} (R : Compact.Seeds U a) :
    Covers U a (Compact.reduce U R) := ⟨rfl,rfl,fun z k ↦ (R z k).enough⟩

def full (B : Routers P X I bits m q) :
    Scheme P X I bits m q (fun z ↦ 1 * 2^(q z+1)) where
  initial z k t x := ((B z k).mark t x).value
  look z k t := ((B z k).load t).value.observer
  menu z k := pool (B z k).keys (m z)

theorem Covers.table (B : Routers P X I bits m q) {R : Sheets q L}
    (ok : ∀ z, Enough (a z) (R z)) : Covers (full B) a (Meter.scheme (kits B R)) :=
  ⟨rfl,rfl,fun z k ↦ Enough.sufficient (ok z) (B z k).keys⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (U : Tagged P X bits m q w) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (a : Nat → Nat)

local notation "G" => fun z ↦ generate (m z) (q z) (h z) (hh z) (K z) (e z)
local notation "played" => fun z x ↦ A z (Derived.tags x)

def shortfall (z k : Nat) (x : Draw (P z) (m z) (q z) (h z)) (t : Transcript (User (m z))) :=
  Game.Accept k true t ∧ ¬ meets (abundant (U.menu z k) (a z) k (all (m z))) k
    (U.initial z k) (U.look z k) (G z) (f z) (A z) x t

def Sparse : Prop := UniformSmall fun z k ↦
  draws (S z) (m z) (q z) (h z)
    ((G z).possible (f z) (played z) k (shortfall U hh K e f A a z k))

def Thin : Prop := UniformSmall fun z k ↦
  law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))
    ((G z).idealSet (f z) (played z) k (shortfall U hh K e f A a z k))

theorem of_scored (valid : ∀ z k, 1 ≤ k →
    Scored (abundant (U.menu z k) (a z) k (all (m z))) k
      (U.initial z k) (U.look z k) (G z) (f z) (A z) (S z)) :
    Sparse U hh K e S f A a := by
  refine ⟨_, Negligible.zero, fun z k hk ↦ le_of_eq (measure_eq_zero_iff_ae_notMem.mpr ?_)⟩
  refine (valid z k hk).mono fun x ok bad ↦ ?_
  obtain ⟨y,score,miss⟩ := bad
  exact miss (ok y score)

variable {U hh K e S f A a} {V : Tagged P X bits m q L}

theorem sparse_iff : Sparse U hh K e S f A w ↔ ExceptionsRare U hh K e S f A := by
  simp only [Sparse,ExceptionsRare,Data.possible,Data.idealSet,shortfall,covered,
    offers_iff_abundant,Set.mem_ofPred_eq,not_forall,exists_prop]

theorem thin_iff : Thin U hh K e S f A w ↔ ScoreRare U hh K e S f A := by
  simp only [Thin,ScoreRare,scoring,Data.idealSet,shortfall,omitted,offers_iff_abundant]

theorem Covers.rare (cover : Covers U a V) (ok : Sparse U hh K e S f A a) :
    ExceptionsRare V hh K e S f A := by
  refine ok.mono fun z k _ ↦ measure_mono ?_
  intro x miss
  by_contra none
  apply miss
  intro y
  dsimp only
  intro score
  rw [← cover.mark, ← cover.watch]
  exact (cover.hit z k).offers (Timing.actual_derived (G z) k (x,y) (fun _ ↦ false)
    (played z x) (f z)) score.1 (of_not_not fun fail ↦ none ⟨y,score,fail⟩)

theorem Covers.score (cover : Covers U a V) (ok : Thin U hh K e S f A a) :
    ScoreRare V hh K e S f A := by
  refine ok.mono fun z k _ ↦ measure_mono ?_
  rintro ω ⟨score,miss⟩
  refine ⟨score, fun rich ↦ miss ?_⟩
  rw [← cover.mark, ← cover.watch]
  exact (cover.hit z k).offers
    (Timing.actual_derived (G z) k ω (fun _ ↦ false) (played z ω.1) (f z)) score.1 rich

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem Thin.sparse (ok : Thin U hh K e S f A a) (pd : PolyBound d)
    (limit : ∀ z, ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), Public.Branching (played z x) (d z)) :
    Sparse U hh K e S f A a := by
  refine (UniformSmall.mul_poly ok pd).mono fun z k _ ↦ ?_
  exact (G z).measure_possible_of_fan _ _ _ _ _ (limit z)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared
