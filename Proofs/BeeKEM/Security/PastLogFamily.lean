module

public import Proofs.BeeKEM.Security.PastLogWindow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.PastLog

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual (magnitude)

variable (C : Meter.Menus m q L) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Complete : Prop :=
  ∀ z k, 1 ≤ k → ∀ b, CompleteAt (C z k) k (hh z) (K z) (e z) (f z) (S z) (A z) b

noncomputable def shortfall : Residual.Amount :=
  fun z k ↦
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    diff (rate (q z) k D (f z) (fun x ↦ A z (Derived.tags x)) (draws (S z) (m z) (q z) (h z)))

abbrev Histories (m q L : Nat → Nat) := ∀ z, Nat → Catalogue (m z) (q z) (L z)

def menus (H : Histories m q L) : Meter.Menus m q L := fun z k ↦ (H z k).menu

def Listed (H : Histories m q L) : Prop :=
  ∀ z k, 1 ≤ k → ∀ b, ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), ∀ y,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let tr := Public.visible ((D.derived (f z)).game.run (A z (Derived.tags x)) k (fun _ ↦ b) (x,y))
    ∀ i : Slot (q z), Screen.Accept k i.val tr → (H z k).Tracks tr i

variable {C hh K e S f A}

theorem Listed.complete {H : Histories m q L} (ok : Listed hh K e S f A H) :
    Complete (menus H) hh K e S f A :=
  fun z k pos b ↦ (ok z k pos b).mono fun _ h y ↦ Catalogue.masks k _ (H z k) (h y)

theorem Complete.eq (ok : Complete C hh K e S f A) (z k : Nat) (pos : 1 ≤ k) :
    Residual.gap (Residual.requiredRules C z k) (hh z) (K z) (e z) (f z) (S z) (A z) k =
      shortfall hh K e S f A z k := by
  simp only [shortfall, rate_eq]
  exact gap_exact _ _ _ _ _ _ _ _ (ok z k pos)

theorem Complete.small_iff (ok : Complete C hh K e S f A) :
    UniformSmall (magnitude (fun z k ↦
      Residual.gap (Residual.requiredRules C z k) (hh z) (K z) (e z) (f z) (S z) (A z) k)) ↔
    UniformSmall (magnitude (shortfall hh K e S f A)) := by
  constructor
  · intro bound
    refine bound.mono fun z k pos ↦ ?_
    simp only [magnitude, ok.eq z k pos, le_refl]
  · intro bound
    refine bound.mono fun z k pos ↦ ?_
    simp only [magnitude, ok.eq z k pos, le_refl]

end Proofs.BeeKEM.Security.Live.Wide.Select.PastLog
