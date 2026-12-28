module

public import Proofs.BeeKEM.Security.LotteryCostRisk

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest

open MeasureTheory IdealSecret Batch.Path
open Meter.Actor (DerivedCode tagged FlexPrice)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h d : Nat → Nat} {σ : Nat → Type}
    (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK) (g : Maps P bits)
    (pad : ∀ z, Bits (bits z)) (A : DerivedCode P bits m q σ)

def Bounded : Prop :=
  ∃ c, PolyBound c ∧ ∀ z k b T x y,
    (monitor (hh z) (fill z) (g z) (pad z) (A z) k b T x y).steps ≤ c z

theorem bounded (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (actor : ∃ p, PolyBound p ∧ FlexPrice p A) :
    Bounded hh fill g pad A := by
  obtain ⟨p,pp,price⟩ := actor
  exact ⟨_, monitor_poly pm pq ph pp, fun z k b ↦
    monitor_steps (hh z) (fill z) (g z) (pad z) (A z) k b (price z)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit) (T : Nat → Check)

noncomputable def shift : Residual.Amount :=
  fun z k ↦ diff (risk (hh z) (fill z) (g z) (pad z) (A z) k (S z) (T z))

noncomputable def total (d : Nat → Nat) : Residual.Amount :=
  fun z k ↦ shift hh fill g pad A S (fun _ ↦ .uncovered) z k +
    shift hh fill g pad A S (fun z ↦ .overflow (d z)) z k

def Never : Prop :=
  ∀ z k, 1 ≤ k → ∀ b, risk (hh z) (fill z) (g z) (pad z) (A z) k (S z) (T z) b = 0

def Infrequent : Prop :=
  ∀ b, UniformSmall (fun z k ↦ ENNReal.ofReal
    (risk (hh z) (fill z) (g z) (pad z) (A z) k (S z) (T z) b))

def Balanced (d : Nat → Nat) : Prop :=
  UniformSmall (Residual.magnitude (total hh fill g pad A S d))

variable {hh fill g pad A S T}

theorem Never.infrequent (ok : Never hh fill g pad A S T) :
    Infrequent hh fill g pad A S T := by
  intro b
  exact ⟨_, Negligible.zero, fun z k pos ↦ by simp [ok z k pos b]⟩

theorem Infrequent.small (ok : Infrequent hh fill g pad A S T) :
    UniformSmall (Residual.magnitude (shift hh fill g pad A S T)) := by
  refine ((ok true).add (ok false)).mono fun z k _ ↦ ?_
  let r := risk (hh z) (fill z) (g z) (pad z) (A z) k (S z) (T z)
  have nn : ∀ b, 0 ≤ r b := risk_nonneg _ _ _ _ _ _ _ _
  rw [← ENNReal.ofReal_add (nn true) (nn false)]
  apply ENNReal.ofReal_le_ofReal
  change |r true - r false| ≤ r true + r false
  simpa only [abs_of_nonneg (nn true), abs_of_nonneg (nn false)] using
    abs_sub (r true) (r false)

theorem balanced_iff
    (ok : UniformSmall (Residual.magnitude
      (shift hh fill g pad A S (fun z ↦ .overflow (d z))))) :
    Balanced hh fill g pad A S d ↔
      UniformSmall (Residual.magnitude (shift hh fill g pad A S (fun _ ↦ .uncovered))) := by
  apply Residual.Close.iff_small
  refine ok.mono fun z k _ ↦ ?_
  simp only [Residual.magnitude, total, add_sub_cancel_left, le_refl]

theorem balanced (miss : Infrequent hh fill g pad A S (fun _ ↦ .uncovered))
    (over : Infrequent hh fill g pad A S (fun z ↦ .overflow (d z))) :
    Balanced hh fill g pad A S d :=
  (balanced_iff over.small).mpr miss.small

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}

variable (hh fill g pad A S) (v : Dual.Consistent K S) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (go : ∀ z, Matches (g z) (e z) (f z))

include v room go

theorem never_clear :
    Never hh fill g pad A S (fun _ ↦ .uncovered) ↔ Clear hh K e S f (tagged A) := by
  unfold Never Clear
  apply forall_congr'
  intro z
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  apply forall_congr'
  intro b
  rw [risk_zero_iff _ _ _ _ _ _ _ (v z) (room z) (go z)]
  simp only [uncovered_iff, tagged]

theorem never_few (d : Nat → Nat) :
    Never hh fill g pad A S (fun z ↦ .overflow (d z)) ↔
      Pins.Few hh K e S f (tagged A) d := by
  unfold Never Pins.Few
  exact forall_congr' fun z ↦ forall_congr' fun k ↦ forall_congr' fun _ ↦
    forall_congr' fun b ↦ risk_few _ _ _ _ _ k _ (v z) (room z) (go z) (d z) b

theorem shift_eq :
    shift hh fill g pad A S (fun _ ↦ .uncovered) =
      remaining hh K e S f (tagged A) := by
  funext z k
  exact congrArg diff (funext (risk_uncovered _ _ _ _ _ k _ (v z) (room z) (go z)))

theorem total_eq (d : Nat → Nat) :
    total hh fill g pad A S d = fun z k ↦ Residual.gap (rules (Pins.choices m q d) z k)
      (hh z) (K z) (e z) (f z) (S z) (tagged A z) k := by
  funext z k
  exact (gap_split (hh z) (fill z) (g z) (pad z) (A z) k (S z) (v z) (room z) (go z) (d z)).symm

theorem small_overflow_iff
    (ok : UniformSmall (Residual.magnitude
      (shift hh fill g pad A S (fun z ↦ .overflow (d z))))) :
    Balanced hh fill g pad A S d ↔ SmallResidue hh K e S f (tagged A) := by
  rw [balanced_iff ok, shift_eq hh fill g pad A S v room go]
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest
