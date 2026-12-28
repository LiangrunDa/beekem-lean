module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalSeed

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

namespace Weight

variable (w)

theorem paid_iff (hh : 0 < h) (le : Contains N M) (fits : bounds c M T) :
    Paid (w.seed c) M N T B ↔ w.cost c M N T ≤ B * w.credit c M N T := by
  rw [Paid,Fintype.card_fin,← Nat.mul_le_mul_right_iff
    (w.cost_pos (M := M) (N := N) (c := c) (T := T)),mul_assoc,
    w.product_rate hh le fits,mul_left_comm B, Nat.mul_le_mul_left_iff (pow_pos (w.size_pos h) _)]

def Fits (c : Seed m q h) (M N : Profile m q) (T : Finset (Coord m q)) (B : Nat) :=
  bounds c M T ∧ w.cost c M N T ≤ B * w.credit c M N T

def Admits (c : Seed m q h) (B k R : Nat) (i : Slot q) (t : Transcript (User m)) :=
  let E := Evidence.byLog q h k t
  ∃ M T, Good E i M ∧ (touched i t.log \ T).card ≤ R ∧ w.Fits c M (roof E M) T B

theorem admits_dense (hh : 0 < h) (yes : w.Admits c B k R i t) :
    Density.Dense (sample (w.seed c)) B k R i t := by
  have : Nonempty (Fin (w.size h)) := ⟨⟨0,w.size_pos h⟩⟩
  obtain ⟨_,_,good,small,fits,cheap⟩ := yes
  exact dense good small ((w.paid_iff hh (RowBox.lower_le good) fits).mpr cheap)

def menu (C : Fin W → Seed m q h) :=
  mix fun y ↦ sample (w.seed (C y))

theorem menu_dense (hh : 0 < h) {C : Fin W → Seed m q h}
    (yes : ∃ y, w.Admits (C y) B k R i t) :
    Density.Dense (w.menu C) (W*B) k R i t := by
  obtain ⟨y,yes⟩ := yes
  simpa only [Fintype.card_fin,menu] using
    mix_dense (f := fun a ↦ sample (w.seed (C a))) (y := y) (w.admits_dense hh yes)

theorem directory (hh : 0 < h) (C : Fin W → Seed m q h) (B : Nat)
    (pos : 0 < B) (nonempty : 0 < W) :
    ∃ D : Fin (W*B*Density.length m q h) → Seed m q h, ∀ k R i t,
      (∃ y, w.Admits (C y) B k R i t) → Near D k R i t := by
  have : Nonempty (Fin W) := ⟨⟨0,nonempty⟩⟩
  have : Nonempty (Fin (w.size h)) := ⟨⟨0,w.size_pos h⟩⟩
  obtain ⟨_,all⟩ := Density.exists_directory (w.menu C) (W*B) (Nat.mul_pos nonempty pos)
  exact ⟨_,fun k R i t yes ↦ all k R i t (w.menu_dense hh yes)⟩

end Weight

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
