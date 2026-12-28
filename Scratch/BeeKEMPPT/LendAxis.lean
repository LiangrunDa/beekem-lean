module

public import Scratch.BeeKEMPPT.LendWatch

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Lend

open Neighborhood (Coord Sub value)
open Copies (Bank bank)

variable {P : Suite} {n m q h : Nat}

open Adaptive
open scoped ENNReal

section
variable (F : Mask m q) (fill : P.SK) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (k : Nat) (A : Family P n m q) (i : Wide.Slot q)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P Unit)

noncomputable def axisRate (event : Draw P m q h → Transcript (User m) → Prop) (b : Bool) :=
  (law (draws S m q h) (uniform n)).real {w | event w.1 (Groups.outcome hh K e f k (A (funds F hh fill w.1)) i b w)}

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem axis_union {I : Type} [Fintype I] (u : I → Draw P m q h → Transcript (User m) → Prop)
    (unique : ∀ x t r s, u r x t → u s x t → r = s) (b : Bool) :
    axisRate F fill hh K e f k A i S (fun x t ↦ ∃ r, u r x t) b =
      ∑ r, axisRate F fill hh K e f k A i S (u r) b := by
  let events (r : I) := {w : Groups.Trial P n m q h | u r w.1 (Groups.outcome hh K e f k (A (funds F hh fill w.1)) i b w)}
  have eq : {w | ∃ r, u r w.1 (Groups.outcome hh K e f k (A (funds F hh fill w.1)) i b w)} = ⋃ r, events r := by
    ext w
    rw [Set.mem_iUnion]
    rfl
  have apart : Pairwise (Function.onFun Disjoint events) :=
    fun _ _ ne ↦ Set.disjoint_left.mpr fun w l r ↦ ne (unique w.1 _ _ _ l r)
  unfold axisRate
  rw [eq]
  apply measureReal_iUnion_fintype apart
  intro r
  apply Past.measurableSet (j := FlexEnd.At.cut i b)
  intro x y same
  simp only [events, Set.mem_ofPred_eq, Groups.outcome, same.1, ReadTree.cut_prefix same.2]

end

variable (F B : Mask m q) (C : Policy m q) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Family P n m q)
    (i : Wide.Slot q) (fill : P.SK) (pad : Bits n)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem axis_split (b : Bool) :
    axisRate F fill hh K e f k A i S (retained C test hh k i) b =
      ∑ y : Rows q, axisRate F fill hh K e f k A i S
        (Fold.retained (C.mask y) (ballot C test k y) hh k i) b := by
  let u (y : Rows q) := Fold.retained (C.mask y) (ballot C test k y) hh k i (P := P)
  have eq : retained C test hh k i (P := P) = fun x t ↦ ∃ y, u y x t := by
    funext x t
    simp only [u, on_cell]
    exact propext ⟨fun yes ↦ ⟨_, yes, rfl⟩, fun ⟨_, yes, _⟩ ↦ yes⟩
  rw [eq]
  exact axis_union F fill hh K e f k A i S u (fun x t l r hl hr ↦
    ((on_cell C test hh k i x t l).mp hl).2.symm.trans
      ((on_cell C test hh k i x t r).mp hr).2) b

theorem axis_cells (b : Bool) :
    axisRate F fill hh K e f k A i S (Fold.retained B test hh k i) b =
      ∑ c : Code B h, axisRate F fill hh K e f k A i S (Fold.cell B test hh k i c) b := by
  have eq : Fold.retained B test hh k i (P := P) =
      fun x t ↦ ∃ c, Fold.cell B test hh k i c x t := by
    funext x t
    simp only [Fold.cell_iff]
    exact propext ⟨fun hit ↦ ⟨_, hit, rfl⟩, fun ⟨_, yes, _⟩ ↦ yes⟩
  rw [eq]
  apply axis_union
  intro x t r s l hit
  exact ((Fold.cell_iff _ _ _ _ _ _ _ _).mp l).2.symm.trans
    ((Fold.cell_iff _ _ _ _ _ _ _ _).mp hit).2

variable (v : Two.Consistent S K)
    (room : Nat.clog 2 (q+2) < h) (pos : ∀ t, test t = true → t.guess = true)

include v room pos

theorem axis_origin (limit : ∀ u tags, Game.QueryBound (A u tags) (q+1))
    (g : MapKey P n) (go : Select.Matches g e f) :
    diff (axisRate F fill hh K e f k A i S (Fold.retained B test hh k i)) =
      ∑ c : Code B h, diff (fun b ↦
        prob F c.profile (Fold.score test hh i c) hh g fill k A pad i b S 0) := by
  have start (c : Code B h) (b : Bool) :
      axisRate F fill hh K e f k A i S (Fold.cell B test hh k i c) b =
        prob F c.profile (Fold.score test hh i c) hh g fill k A pad i b S 0 := by
    rw [← watched_first F c.profile (Fold.score test hh i c) hh g fill k A pad i S limit room go v b]
    unfold axisRate
    congr 1
    ext w
    exact (Fold.watched B test hh K e f k (A (funds F hh fill w.1)) i (limit _) room pos c _ _).symm
  simp only [diff, axis_cells, Finset.sum_sub_distrib, start]

end Lend

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
