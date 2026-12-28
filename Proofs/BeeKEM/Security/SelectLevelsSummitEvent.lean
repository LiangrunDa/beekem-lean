module

public import Proofs.BeeKEM.Security.SelectLevelsSummitPart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω Y : Type} [DecidableEq U] {d j k u v : Nat}

open Wide.Select.Common.Pack
variable {c : Nat}

variable (D : Data U Ω P n) (f : Transform Ω n)
    (A : Ω → Veil.Player U P n) (k : Nat) (b : Bool)

def event (i : Slot q) :=
  D.derivedEvent f (fun x ↦ part (i.val+1) (A x)) k b

theorem event_iff (i : Slot q) (ω : Coins Ω (Bits n)) :
    ω ∈ event D f A k b i ↔
      ω ∈ D.derivedEvent f A k b ∧
      top ((D.derived f).game.run (A ω.1) k (fun _ ↦ b) ω).log = i.val+1 :=
  accept D f k ω (fun _ ↦ b) (i.val+1) (A ω.1)

theorem partition (lim : ∀ x, Game.QueryBound (A x) (q+1)) :
    D.derivedEvent f A k b = ⋃ i : Slot q, event D f A k b i := by
  ext ω
  rw [Set.mem_iUnion]
  constructor
  · intro yes
    let l := ((D.derived f).game.run (A ω.1) k (fun _ ↦ b) ω).log
    have pos := positive l
    have le : top l ≤ q+1 := upper D f k ω (fun _ ↦ b) (lim ω.1)
    let i : Slot q := ⟨top l - 1,by omega⟩
    exact ⟨i,(event_iff D f A k b i ω).mpr ⟨yes,(Nat.sub_add_cancel pos).symm⟩⟩
  rintro ⟨i,hit⟩
  exact ((event_iff D f A k b i ω).mp hit).1

theorem disjoint {i j : Slot q} (ne : i ≠ j) :
    Disjoint (event D f A k b i) (event D f A k b j) := by
  refine Set.disjoint_left.mpr fun ω hi hj ↦ ?_
  have a := ((event_iff D f A k b i ω).mp hi).2
  have t := ((event_iff D f A k b j ω).mp hj).2
  exact ne (Fin.ext (Nat.succ.inj (a.symm.trans t)))

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure (Coins Ω (Bits n))) [IsFiniteMeasure μ]

theorem mass (lim : ∀ x, Game.QueryBound (A x) (q+1)) :
    μ.real (D.derivedEvent f A k b) =
      ∑ i : Slot q, μ.real (event D f A k b i) := by
  rw [partition D f A k b lim]
  exact measureReal_iUnion_fintype (fun _ _ ↦ disjoint D f A k b)
    (fun _ ↦ D.derived_measurable f _ k b)

theorem difference (lim : ∀ x, Game.QueryBound (A x) (q+1)) :
    diff (fun b ↦ μ.real (D.derivedEvent f A k b)) =
      ∑ i : Slot q, diff (fun b ↦ μ.real (event D f A k b i)) := by
  simp only [diff]
  rw [mass D f A k true μ lim,mass D f A k false μ lim,Finset.sum_sub_distrib]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit
