module

public import Proofs.BeeKEM.Security.SelectLevelsReserveRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

def miss (L : Finset (Plan m q)) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Screen.Accept k i.val t ∧ plan i t ∉ L

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
    (L : Finset (Plan m q))

noncomputable def rest :=
  diff (Groups.publicRate hh K e f k A S (miss L k i))

theorem rest_all :
    rest hh K e f k A i S Finset.univ = 0 := by
  have empty (b : Bool) : Endpoint.actual (generate m q h hh K e) f
      (fun x ↦ A (Derived.tags x)) k (fun _ ↦ miss Finset.univ k i) b = ∅ := by
    ext ω
    exact iff_of_false (fun h ↦ h.2 (Finset.mem_univ _)) id
  simp only [rest,diff,Groups.publicRate,Groups.originalRate,empty,measureReal_empty,sub_zero]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
variable {a : Target.Choice m q}

theorem difference (before : ∀ tags, Target.Before a (A tags))
    (lim : ∀ tags, Game.QueryBound (A tags) (q+1)) :
    let D := generate m q h hh K e
    let μ := law (draws S m q h) (uniform n)
    let B := fun x : Draw P m q h ↦ A (Derived.tags x)
    diff (fun b ↦ μ.real (D.derivedEvent f B k b)) - rest hh K e f k A a.2.2.1 S L =
      ∑ d ∈ L, diff (fun b ↦ μ.real (event D f B k b a.2.2.1 d)) := by
  intro D μ B
  let j := a.2.2.1
  let R := Groups.publicRate hh K e f k A S
  have eq (b : Bool) : R (miss L k j) b = R (Screen.Accept k j.val) b -
      ∑ d ∈ L, μ.real (event D f B k b j d) := by
    rw [← mass]
    exact Groups.public_sdiff hh K e f k A S (w := included L k j) (fun _ h ↦ h.1)
      (fun t ↦ by unfold miss included; tauto) b
  have main := Groups.target_score hh K e f k A j S ⟨a,rfl,before⟩ lim
  refine Eq.trans (congrArg (· - rest hh K e f k A j S L) main) ?_
  change diff (R (Screen.Accept k j.val)) - diff (R (miss L k j)) =
    ∑ d ∈ L, diff (fun b ↦ μ.real (event D f B k b j d))
  simp only [diff,eq,Finset.sum_sub_distrib]
  ring

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
