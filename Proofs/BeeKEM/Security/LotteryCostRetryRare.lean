module

public import Proofs.BeeKEM.Security.LotteryCostRetryRisk

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile

open MeasureTheory IdealSecret Batch.Path
open Meter.Actor (DerivedCode tagged FlexPrice)
open Audit.Honest (Maps)
open Residual (magnitude Close)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h w a p : Nat → Nat} {σ : Nat → Type}
    {C : Meter.Menus m q w}
    (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK) (g : Maps P bits)
    (pad : ∀ z, Bits (bits z)) (A : DerivedCode P bits m q σ)
    (U : Catalogs C) (pos : ∀ z, 0 < a z)

def Timed : Prop :=
  ∃ c, PolyBound c ∧ ∀ z k, 1 ≤ k → ∀ b s x, ((U z k).run (hh z) (fill z) (g z) (pad z)
    (A z) k b (Nat.mul_pos (pos z) (Nat.succ_pos z)) s x).steps ≤ c z

theorem timed (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pw : Short w) (pa : PolyBound a) (pp : PolyBound p) (cost : Costed U p)
    (actor : ∃ r, PolyBound r ∧ FlexPrice r A) :
    Timed hh fill g pad A U pos := by
  obtain ⟨r,pr,price⟩ := actor
  exact ⟨_, Catalog.run_poly pm pq ph pw (length_poly pa) pp pr, fun z k hk b ↦
    (U z k).run_steps (hh z) (fill z) (g z) (pad z) (A z) k b _ (cost z k hk) (price z)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit)

noncomputable def skipped (b : Bool) : Residual.Amount :=
  fun z k ↦ loss (hh z) (fill z) (g z) (pad z) (A z) k b (S z) (U z k)
    (Nat.mul_pos (pos z) (Nat.succ_pos z))

noncomputable def error : Residual.Amount :=
  fun z k ↦ diff (fun b ↦ skipped hh fill g pad A U pos S b z k)

noncomputable def sparseMass (C : Meter.Menus m q w) (a : Nat → Nat) (b : Bool) :
    Residual.Amount :=
  fun z k ↦ low (hh z) (fill z) (g z) (pad z) (A z) k b (S z) (C z k) (a z)

def RareLow (C : Meter.Menus m q w) (a : Nat → Nat) : Prop :=
  ∀ b, UniformSmall (fun z k ↦ ENNReal.ofReal (sparseMass hh fill g pad A S C a b z k))

def RareMiss : Prop :=
  ∀ b, UniformSmall (fun z k ↦ ENNReal.ofReal (skipped hh fill g pad A U pos S b z k))

variable {hh fill g pad A U pos S}

theorem RareMiss.small (ok : RareMiss hh fill g pad A U pos S) :
    UniformSmall (magnitude (error hh fill g pad A U pos S)) := by
  refine ((ok true).add (ok false)).mono fun z k _ ↦ ?_
  let r := fun b ↦ skipped hh fill g pad A U pos S b z k
  have nn : ∀ b, 0 ≤ r b := fun _ ↦ loss_nonneg _ _ _ _ _ _ _ _ _ _
  rw [← ENNReal.ofReal_add (nn true) (nn false)]
  apply ENNReal.ofReal_le_ofReal
  change |r true - r false| ≤ r true + r false
  simpa only [abs_of_nonneg (nn true), abs_of_nonneg (nn false)] using abs_sub (r true) (r false)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem RareLow.rare (ok : RareLow hh fill g pad A S C a)
    (pq : PolyBound q) (U : Catalogs C) (pos : ∀ z, 0 < a z) :
    RareMiss hh fill g pad A U pos S := by
  intro b
  refine ((ok b).add (small_delta pq)).mono fun z k _ ↦ ?_
  exact (ENNReal.ofReal_le_ofReal (loss_le (hh z) (fill z) (g z) (pad z)
    (A z) k b (S z) (U z k) (pos z) (Nat.succ_pos z))).trans ENNReal.ofReal_add_le

variable {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    (hh fill g pad A S U pos)
    (v : Dual.Consistent K S) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (go : ∀ z, Matches (g z) (e z) (f z))

include v room go

theorem frequent_iff :
    Frequent C hh K e S f (tagged A) a ↔
      ∀ z k, 1 ≤ k → ∀ b, sparseMass hh fill g pad A S C a b z k = 0 := by
  unfold Frequent
  exact forall_congr' fun z ↦ forall_congr' fun k ↦ forall_congr' fun _ ↦
    (low_iff (hh z) (fill z) (g z) (pad z) (A z) k (S z) (v z) (room z) (go z) _ _).symm

theorem rare_of_frequent (ok : Frequent C hh K e S f (tagged A) a) :
    RareLow hh fill g pad A S C a := by
  have zero := (frequent_iff hh fill g pad A S v room go).mp ok
  intro b
  exact ⟨_, Negligible.zero, fun z k hk ↦ by simp [zero z k hk b]⟩

theorem part_eq :
    part (drawsFor C pos) hh K e S f (tagged A) =
      fun z k ↦ remaining hh K e S f (tagged A) z k + error hh fill g pad A U pos S z k := by
  funext z k
  exact residual_loss (hh z) (fill z) (g z) (pad z) (A z) k (S z) (v z)
    (room z) (go z) (U z k) (Nat.mul_pos (pos z) (Nat.succ_pos z))

theorem close_of_error (ok : UniformSmall (magnitude (error hh fill g pad A U pos S))) :
    Close (part (drawsFor C pos) hh K e S f (tagged A)) (remaining hh K e S f (tagged A)) := by
  rw [part_eq hh fill g pad A U pos S v room go]
  refine ok.mono fun z k _ ↦ ?_
  simp only [magnitude, add_sub_cancel_left, le_refl]

theorem close_of_rare (U : Catalogs C) (pq : PolyBound q) (ok : RareLow hh fill g pad A S C a) :
    Close (part (drawsFor C pos) hh K e S f (tagged A)) (remaining hh K e S f (tagged A)) :=
  close_of_error hh fill g pad A U pos S v room go (ok.rare pq U pos).small

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile
