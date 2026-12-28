module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalChoose

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required Contains)
open Cover (touched)
open Levels.Retention (Good level want)
open RowBox (CloseTo roof)
open Density (Needed Works Dense)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {B : Nat} {w : Weight}

def width (m q h W B : Nat) :=
  (Fintype.card (Coord m q)+1) * (W * budget B * Density.length m q h)

def Covers (C : Fin W → Seed m q h) (B : Nat) (D : Fin r → Seed m q h) :=
  ∀ k R i t, (∃ a, Affordable (C a) B k R i t) → Near D k R i t

theorem exists_table (hh : 0 < h) (C : Fin W → Seed m q h) (B : Nat) (pos : 0 < B) :
    ∃ D : Fin (width m q h W B) → Seed m q h, Covers C B D := by
  by_cases nonempty : 0 < W
  · let n := Fintype.card (Coord m q)+1
    let size := W * budget B * Density.length m q h
    choose D yes using fun j : Fin n ↦
      (bias j.val).directory hh C (budget B) (budget_pos pos) nonempty
    let book (a : Fin (n*size)) :=
      let xy : Fin n × Fin size := finProdFinEquiv.symm a
      D xy.1 xy.2
    refine ⟨book,?_⟩
    rintro k R i t ⟨a,paid⟩
    obtain ⟨j,cover⟩ := bias_of_affordable paid
    obtain ⟨v,hit⟩ := yes j k R i t ⟨a,cover⟩
    refine ⟨finProdFinEquiv (j,v),?_⟩
    simp only [book,Equiv.symm_apply_apply]
    exact hit
  refine ⟨fun _ ↦ Replay.Nearby.blank ..,?_⟩
  rintro k R i t ⟨a,_⟩
  exact (nonempty (Nat.zero_lt_of_lt a.isLt)).elim

noncomputable def book (hh : 0 < h) (C : Fin W → Seed m q h) (B : Nat) (pos : 0 < B) :=
  Classical.choose (exists_table hh C B pos)

theorem book_covers (hh : 0 < h) (C : Fin W → Seed m q h) (B : Nat) (pos : 0 < B) :
    Covers C B (book hh C B pos) :=
  Classical.choose_spec (exists_table hh C B pos)

theorem book_bias (hh : 0 < h) (C : Fin W → Seed m q h) (B : Nat) (pos : 0 < B)
    (base : w.base = 1) (a : Fin W) (yes : w.Admits (C a) B k R i t) :
    Near (book hh C (B^2) (pow_pos pos _)) k R i t :=
  book_covers hh C _ _ k R i t ⟨a,affordable_of_bias base yes⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
