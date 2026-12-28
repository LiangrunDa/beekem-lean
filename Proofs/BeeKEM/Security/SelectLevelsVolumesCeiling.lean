module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesPool

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (Good)
open TracePlan (required)
open Density (Dense Serves)
open Histograms (Group Shape shape act symmetric orbit representative)
open Cover (touched)

variable {t : Transcript (User m)} {i j : Slot q} {hh : 0 < h}
    {a b r k B R L W : Nat} {c : Seed m q h}

open Levels.Retention (meet asProfile level want)
open RowBox (changes)
open TracePlan (Contains)

variable {E : Evidence m q h} {A : User m → Bool} {M N : Profile m q}
    {l v : Fin (h+1)}

def restrict (E : Evidence m q h) (A : User m → Bool) : Evidence m q h :=
  {E with initial := A}

def permits (E : Evidence m q h) (c : Seed m q h) (A : User m → Bool) :=
  (∀ x, c.1 x = true → A x = true) ∧ (∀ x, A x = true → E.initial x = true)

def ceiling (E : Evidence m q h) (A : User m → Bool) := (restrict E A).optimal

theorem ceiling_left (E : Evidence m q h) (A : User m → Bool) :
    (ceiling E A).initial = A :=
  ((restrict E A).fill_partial le_rfl).init

theorem ceiling_cap (E : Evidence m q h) (A : User m → Bool) :
    ∀ j, (ceiling E A).keep j ≤ h :=
  (restrict E A).optimal_le

theorem ceiling_valid (allowed : ∀ x, A x = true → E.initial x = true) :
    E.Valid (ceiling E A) :=
  ⟨fun x on ↦ allowed x (by rwa [ceiling_left] at on), (restrict E A).optimal_valid.2⟩

theorem ceiling_upper (valid : E.Valid M) (cap : ∀ j, M.keep j ≤ h)
    (le : ∀ x, M.initial x = true → A x = true) : Contains (ceiling E A) M := by
  have ok : (restrict E A).Valid M := ⟨le,valid.2⟩
  refine ⟨fun x on ↦ by rw [ceiling_left]; exact le x on,fun j ↦ ?_⟩
  exact (min_eq_left (cap j)).symm.le.trans (ok.le_optimal j)

def added (i : Slot q) (t : Transcript (User m)) (c : Seed m q h) (A : User m → Bool) :=
  (touched i t.log).toLeft.filter fun x ↦ A x ≠ c.1 x

def short (E : Evidence m q h) (A : User m → Bool) (i : Slot q) (t : Transcript (User m))
    (a : Nat) :=
  (touched i t.log).toRight.filter fun j ↦ (ceiling E A).keep j < a

def cost (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) (c : Seed m q h)
    (A : User m → Bool) (l v : Fin (h+1)) :=
  (added i t c A).card + ((Strata.above hh i t v.val).card +
    (short (Evidence.byLog q h k t) A i t l.val).card)

def crop (l v : Fin (h+1)) (c : Seed m q h) : Seed m q h :=
  (c.1,fun j ↦ max l (min v (c.2 j)))

theorem crop_val (l v : Fin (h+1)) (c : Seed m q h) (j : Slot q) :
    ((crop l v c).2 j).val = max l.val (min v.val (c.2 j).val) := by
  simp [crop]

theorem crop_small (le : l ≤ v) (c : Seed m q h) :
    volume (crop l v c) ≤ (q+2)^(v.val+1-l.val) := by
  apply few_heights
  have size : (univ.image (crop l v c).2).card ≤ (Icc l.val v.val).card := by
    refine card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
    intro y mem
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    rw [SetLike.mem_coe,mem_Icc,crop_val]
    exact ⟨le_max_left _ _,max_le le (min_le_left _ _)⟩
  simpa only [Nat.card_Icc] using size

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes
