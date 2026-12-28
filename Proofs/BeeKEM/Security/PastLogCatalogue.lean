module

public import Proofs.BeeKEM.Security.PastLogSame
public import Proofs.BeeKEM.Security.ResidualCause

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.PastLog

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

open Residual (requiredScreen requiredScreen_iff timely timely_iff timely_of_required)

structure Catalogue (m q L : Nat) where
  past : Slot q → Fin L → Transcript (User m)
  fallback : Fin L

variable (C : Menu m q L) (k : Nat) (t : Transcript (User m))

def HasMasks : Prop :=
  ∀ i : Slot q, Screen.Accept k i.val t → ∃ r, C.mask i r = least t.dag t.log i

theorem exact_screen (ok : HasMasks C k t) : requiredScreen C k t = timely q k t := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨timely_of_required C k t, fun time ↦ (requiredScreen_iff C k t).mpr fun i score ↦
    C.coversRequired_of_least (ok i score) ((timely_iff k t).mp time i score)⟩

namespace Catalogue

variable (D : Catalogue m q L)

def menu : Menu m q L where
  mask i r := least (D.past i r).dag (D.past i r).log i
  active _ _ := least_active _ _ _
  fallback := D.fallback

def Tracks (t : Transcript (User m)) (i : Slot q) : Prop := ∃ r, Same (D.past i r) t i

theorem tracks_mask {i : Slot q} (ok : Tracks D t i) :
    ∃ r, D.menu.mask i r = least t.dag t.log i := by
  obtain ⟨r, same⟩ := ok
  exact ⟨r, same.mask⟩

theorem masks (cover : ∀ i : Slot q, Screen.Accept k i.val t → Tracks D t i) :
    HasMasks D.menu k t := fun _ sc ↦ tracks_mask _ _ (cover _ sc)

theorem fixed (s : Slot q → Transcript (User m)) (i : Slot q) (same : Same (s i) t i) :
    Tracks (⟨fun j _ ↦ s j, (0 : Fin 1)⟩ : Catalogue m q 1) t i := ⟨0,same⟩

end Catalogue

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit) (A : Derived.Tagged P n m q)

def CompleteAt (b : Bool) : Prop :=
  ∀ᵐ x ∂draws S m q h, ∀ y,
    let D := generate m q h hh K e
    let tr := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ b) (x,y))
    HasMasks C k tr

theorem missed_exact (b : Bool) (full : CompleteAt C k hh K e f S A b) :
    Residual.missed (requiredScreen C k) hh K e f S A k b =
      Residual.missed (timely q k) hh K e f S A k b := by
  let D := generate m q h hh K e
  have fst : MeasurePreserving Prod.fst (law (draws S m q h) (uniform n)) (draws S m q h) :=
    measurePreserving_fst
  refine measureReal_congr ((fst.quasiMeasurePreserving.ae full).mono fun w h ↦ ?_)
  let t := Public.visible ((D.derived f).game.run (A (Derived.tags w.1)) k (fun _ ↦ b) w)
  change Residual.outside (requiredScreen C k) k t ↔ Residual.outside (timely q k) k t
  rw [Residual.outside, Residual.outside, exact_screen C k t (h w.2)]

theorem gap_exact (full : ∀ b, CompleteAt C k hh K e f S A b) :
    Residual.gap (requiredScreen C k) hh K e f S A k =
      Residual.gap (timely q k) hh K e f S A k :=
  congrArg₂ (· - ·) (missed_exact C k hh K e f S A true (full true))
    (missed_exact C k hh K e f S A false (full false))

end Proofs.BeeKEM.Security.Live.Wide.Select.PastLog
