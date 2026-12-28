module

public import Proofs.BeeKEM.Security.CoverBound
public import Proofs.BeeKEM.Security.PastLogFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Cover

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Neighborhood (Coord)

def Logarithmic (d : Nat → Nat) : Prop :=
  ∃ c z₀ : Nat, ∀ z ≥ z₀, d z ≤ Nat.log 2 (z^c)

variable {d : Nat → Nat}

theorem log_iff : Logarithmic d ↔ PolyBound (fun z ↦ 2 ^ d z) := by
  constructor
  · rintro ⟨c,N,le⟩
    refine ⟨c,max N 1,fun z good ↦ ?_⟩
    have hz : 1 ≤ z := (le_max_right _ _).trans good
    exact Nat.pow_le_of_le_log (by positivity) (le z ((le_max_left _ _).trans good))
  · rintro ⟨c,N,le⟩
    refine ⟨c,N,fun z good ↦ le_of_not_gt fun above ↦ ?_⟩
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (z^c)
    exact h.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) above).trans (le z good))

def width (m q d : Nat → Nat) (z : Nat) : Nat :=
  CoveringArray.width (Fintype.card (Coord (m z) (q z))) (d z)

theorem width_poly (pm : PolyBound m) (pq : PolyBound q) (pd : Logarithmic d) :
    PolyBound (width m q d) := by
  have pc : PolyBound (fun z ↦ Fintype.card (Coord (m z) (q z))) := by
    simp only [Coord, User, Slot, Fintype.card_sum, Fintype.card_fin]
    exact (pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))
  exact (log_iff.mp pd).mul (((PolyBound.const 2).mul pc).add (PolyBound.const 1))

structure Tables (m q d L : Nat → Nat) where
  table : ∀ z, CoveringArray.Table (Coord (m z) (q z)) (L z)
  pos : ∀ z, 0 < L z
  cover : ∀ z, CoveringArray.Covers (d z) (table z)

theorem exists_tables (m q d : Nat → Nat) :
    Nonempty (Tables m q d (width m q d)) := by
  choose T valid using fun z ↦ CoveringArray.exists_table (Coord (m z) (q z)) (d z)
  exact ⟨T,fun z ↦ by unfold width CoveringArray.width; positivity,valid⟩

def Tables.menus (T : Tables m q d L) : Meter.Menus m q L :=
  fun z _ ↦ menu (T.table z) (T.pos z)

variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Few (d : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ b, Small (hh z) (K z) (e z) (f z) (S z) (A z) k (d z) b

abbrev need (q : Nat → Nat) := fun z ↦ q z - 1

theorem few (limit : ∀ z a, Game.QueryBound (A z a) (q z+1)) : Few hh K e S f A (need q) :=
  fun z k _ ↦ small _ _ _ _ _ _ k (limit z)

variable {hh K e S f A} (T : Tables m q d L) (ok : Few hh K e S f A d)

include ok

theorem Tables.eq (z k : Nat) (pos : 1 ≤ k) :
    Residual.gap (Residual.requiredRules T.menus z k) (hh z) (K z) (e z) (f z) (S z) (A z) k =
      PastLog.shortfall hh K e S f A z k :=
  gap_eq _ _ _ _ _ _ _ _ _ (T.cover z) (ok z k pos)

theorem Tables.small_iff :
    UniformSmall (Residual.magnitude (fun z k ↦
      Residual.gap (Residual.requiredRules T.menus z k) (hh z) (K z) (e z) (f z) (S z) (A z) k)) ↔
    UniformSmall (Residual.magnitude (PastLog.shortfall hh K e S f A)) := by
  constructor
  · intro bound
    refine bound.mono fun z k pos ↦ ?_
    simp only [Residual.magnitude, T.eq ok z k pos, le_refl]
  · intro bound
    refine bound.mono fun z k pos ↦ ?_
    simp only [Residual.magnitude, T.eq ok z k pos, le_refl]

end Proofs.BeeKEM.Security.Live.Wide.Select.Cover
