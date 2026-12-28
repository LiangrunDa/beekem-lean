module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRetain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Fold

open Phase.Private.Single

variable (F : Mask m q) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

open Groups (originalRate)

theorem union {I : Type} [Fintype I] (u : I → Draw P m q h → Transcript (User m) → Prop)
    (unique : ∀ x t r s, u r x t → u s x t → r = s) (b : Bool) :
    originalRate hh K e f k A S (fun x t ↦ ∃ r, u r x t) b =
      ∑ r, originalRate hh K e f k A S (u r) b := by
  let D := generate m q h hh K e
  let B := fun x : Draw P m q h ↦ A (Derived.tags x)
  let events := fun r ↦ Endpoint.actual D f B k (u r) b
  have eq : Endpoint.actual D f B k (fun x t ↦ ∃ r, u r x t) b = ⋃ r, events r := by
    ext w
    rw [Set.mem_iUnion]
    rfl
  have apart : Pairwise (Function.onFun Disjoint events) :=
    fun _ _ ne ↦ Set.disjoint_left.mpr fun w l r ↦ ne (unique w.1 _ _ _ l r)
  unfold originalRate
  rw [eq]
  exact measureReal_iUnion_fintype apart (fun _ ↦ Endpoint.measurable D f B k _ b)

theorem split (b : Bool) :
    originalRate hh K e f k A S (retained F test hh k i) b =
      ∑ c : Code F h, originalRate hh K e f k A S (cell F test hh k i c) b := by
  have eq : retained F test hh k i (P := P) = fun x t ↦ ∃ c, cell F test hh k i c x t := by
    funext x t
    apply propext
    simp only [cell_iff]
    exact ⟨fun hit ↦ ⟨_,hit,rfl⟩,fun ⟨_,yes,_⟩ ↦ yes⟩
  rw [eq]
  apply union
  intro x t r s l h
  exact ((cell_iff _ _ _ _ _ _ _ _).mp l).2.symm.trans ((cell_iff _ _ _ _ _ _ _ _).mp h).2

variable (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h)
    (locked : ∃ d : Target.Choice m q, i = d.2.2.1 ∧ ∀ tags, Target.Before d (A tags))
    (pos : ∀ t, test t = true → t.guess = true)

variable (g : MapKey P n) (fill : P.SK) (pad : Bits n)
    (go : Matches g e f) (v : Two.Consistent S K)

include limit room locked pos go v

theorem begin_cell (c : Code F h) (b : Bool) :
    originalRate hh K e f k A S (cell F test hh k i c) b =
      prob c.profile (score test hh i c) hh g fill k A pad i b S 0 := by
  obtain ⟨d,rfl,before⟩ := locked
  rw [← watched_first _ _ _ _ limit room _ _ _ _ _ _ go v b]
  unfold originalRate Measure.real
  rw [Endpoint.law_eq _ _ _ _ d _ _ (fun _ ↦ before _) (fun _ ↦ limit _)]
  congr 2
  ext w
  exact (watched F test hh K e f k A _ limit room pos c _ _).symm

theorem origin :
    diff (originalRate hh K e f k A S (retained F test hh k i)) =
      ∑ c : Code F h, diff (fun b ↦ prob c.profile (score test hh i c) hh g fill k A pad i b S 0) := by
  simp only [diff,split,Finset.sum_sub_distrib,
    begin_cell F test hh K e f k A i S limit room locked pos g fill pad go v]

end Fold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
