module

public import Proofs.BeeKEM.Security.CommonSampleConcrete
public import Proofs.BeeKEM.Security.CommonCostMixProbe
public import Proofs.BeeKEM.Security.RetryTransfer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h L M B u a w r : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Compile (Catalog Schedule)
open Residual (Rules Amount magnitude)

def unrestricted (m : Nat → Nat) : Rules m := fun z _ ↦ Mass.any (m z)

def Eligible (p : Rules m) : Prop := ∀ z k, 1 ≤ k → Mass.Admits (p z k) k

theorem unrestricted_eligible : Eligible (unrestricted m) := fun _ _ _ ↦ Mass.admits_any

abbrev length := Lottery.Retry.length

theorem long (pos : ∀ z, 0 < a z) (z : Nat) : 0 < length a z :=
  Nat.mul_pos (pos z) (Nat.succ_pos z)

section Values

variable (C : Catalog m q w) (use : Schedule m) (p : Rules m)
    (len : ∀ z, 0 < L z) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (S : ∀ z, Sources (P z) Unit) (A : Derived.Actors P bits m q)

noncomputable def part : Amount :=
  fun z k ↦ residual (sample (C z k) (len z)) k (use z k) (hh z) (K z) (e z) (f z) (S z) (A z)

noncomputable def delta : Amount :=
  fun z k ↦ monitored (sample (C z k) (len z)) k (use z k) (p z k)
    (hh z) (K z) (e z) (f z) (S z) (A z)

noncomputable def charge : Amount :=
  fun z k ↦ risk (sample (C z k) (len z)) k (use z k) (p z k)
    (hh z) (K z) (e z) (f z) (S z) (A z)

noncomputable def densityLoss (a : Nat → Nat) : Amount :=
  fun z k ↦ low (C z k) k (use z k) (p z k) (hh z) (K z) (e z) (f z) (S z) (A z) (a z)

noncomputable def increase : Amount :=
  fun z k ↦ max 0 (drift k (p z k) (hh z) (K z) (e z) (f z) (S z) (A z))

def Rare (a : Nat → Nat) : Prop :=
  UniformSmall (magnitude (densityLoss C use p hh K e f S A a)) ∧
    UniformSmall (magnitude (increase p hh K e f S A))

theorem rare_all (a : Nat → Nat) :
    Rare C use (unrestricted m) hh K e f S A a ↔
      UniformSmall (magnitude (densityLoss C use (unrestricted m) hh K e f S A a)) := by
  refine ⟨And.left, fun small ↦ ⟨small,small.mono ?_⟩⟩
  intro z k _
  simp [increase, magnitude, unrestricted, drift, diff, Mass.active, Mass.event, Mass.any]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem charge_small (pos : ∀ z, 0 < a z) (rare : Rare C use p hh K e f S A a) :
    UniformSmall (magnitude (charge C use p (long pos) hh K e f S A)) := by
  have exp : UniformSmall (fun z _ ↦ ENNReal.ofReal (error (z+1))) :=
    ⟨_, Lottery.Retry.exponential, fun _ _ _ ↦ le_rfl⟩
  refine ((rare.1.add exp).add rare.2).mono fun z k _ ↦ ?_
  have le := risk_le (C z k) k (use z k) (p z k)
    (hh z) (K z) (e z) (f z) (S z) (A z) (pos z) (Nat.succ_pos z)
  unfold magnitude charge densityLoss increase
  rw [abs_of_nonneg (risk_nonneg ..), abs_of_nonneg (show 0 ≤ low _ _ _ _ _ _ _ _ _ _ _
    from measureReal_nonneg), abs_of_nonneg (le_max_left ..)]
  exact (ENNReal.ofReal_le_ofReal le).trans
    (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl))

end Values

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample
