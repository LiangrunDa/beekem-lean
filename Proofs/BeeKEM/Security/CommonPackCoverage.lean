module

public import Proofs.BeeKEM.Security.CommonPackSchedule
public import Proofs.BeeKEM.Security.CommonRouteRiskFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h L M B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

namespace Schedule

variable (F : Schedule m q B)

def Qualifies (z k : Nat) (t : Transcript (User (m z))) : Prop :=
  ∃ i, ValidMask (F.use z k) k t (((F.table z k).planWith (F.slice z k)).selected i t)

theorem qualifies_iff (z k : Nat) (t : Transcript (User (m z))) :
    F.Qualifies z k t ↔ (F.designs z k).ok t = true :=
  ((F.table z k).admittedWith (F.slice z k) (F.pos z) k (F.use z k) t).symm

def fixed : Route.Routes P (fun _ ↦ Unit) m q h := fun _ _ _ ↦ ()

def menus : Route.Meter.Designs (fun _ ↦ Unit) m q (width q B) (fun _ ↦ 1) :=
  fun z k _ ↦ F.designs z k

variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Covered : Prop :=
  ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), ∀ y,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let t := Public.visible ((D.derived (f z)).game.run (A z (Derived.tags x)) k
      (fun _ ↦ false) (x,y))
    Game.Accept k true t → F.Qualifies z k t

def Rare : Prop :=
  UniformSmall fun z k ↦ draws (S z) (m z) (q z) (h z) {x | ∃ y,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let t := Public.visible ((D.derived (f z)).game.run (A z (Derived.tags x)) k
      (fun _ ↦ false) (x,y))
    Game.Accept k true t ∧ ¬F.Qualifies z k t}

theorem rare (ok : F.Covered hh K e S f A) : F.Rare hh K e S f A := by
  refine ⟨_,Negligible.zero,?_⟩
  intro z k hk
  apply le_of_eq
  apply measure_eq_zero_iff_ae_notMem.mpr
  exact (ok z k hk).mono fun _ full ⟨y,yes,no⟩ ↦ no (full y yes)

theorem rare_fixed (ok : F.Rare hh K e S f A) : Route.Rare fixed F.menus hh K e S f A := by
  refine UniformSmall.mono ok fun z k _ ↦ measure_mono ?_
  rintro x ⟨y,hit,no⟩
  exact ⟨y,hit,fun yes ↦ Bool.false_ne_true (no.symm.trans ((F.qualifies_iff z k _).mp yes))⟩

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem gap_small (ok : F.Rare hh K e S f A) :
    UniformSmall (Residual.magnitude fun z k ↦ Residual.gap (F.designs z k).ok
      (hh z) (K z) (e z) (f z) (S z) (A z) k) :=
  Route.residual_small fixed F.menus hh K e S f A (F.rare_fixed hh K e S f A ok)

end Schedule

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Online
