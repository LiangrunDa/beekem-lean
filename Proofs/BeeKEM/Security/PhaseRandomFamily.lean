module

public import Proofs.BeeKEM.Security.PhaseRandom
public import Proofs.BeeKEM.Security.PhaseApproximate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Randomize

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h N B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual (Amount)

variable {w L : Nat → Nat}

def product (w L : Nat → Nat) := fun z ↦ w z * L z

noncomputable def avg (w : Nat → Nat) (f : Nat → Amount) : Amount :=
  fun z k ↦ mean (fun i : Fin (w z) ↦ f i.val z k)

variable {a : Amount} {r u : Nat → Amount}

abbrev Original (P : Nat → Suite) (bits m q h L : Nat → Nat) :=
  Bool → Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
    (fun z ↦ L z * Wide.budget q z)

def raw (w : Nat → Nat) (D : Nat → Original P bits m q h L) :
    Original P bits m q h (product w L) :=
  fun b z k ↦ collect fun i : Fin (w z) ↦ D i.val b z k

noncomputable def rawTerm (D : Original P bits m q h L)
    (S : ∀ z, Sources (P z) Unit) (b : Bool) : Amount :=
  fun z k ↦ rawDelta (Plain.inputs m q h S bits z) (D b z k)

theorem raw_estimate (D : Nat → Original P bits m q h (Phase.width bits q N B))
    (pos : ∀ z, 0 < w z) (pn : ∀ z, 0 < N z)
    (bound : ∀ i, Auto.Estimate N q h B a (rawTerm (D i) S) (r i) (u i)) :
    Auto.Estimate N q h B a (rawTerm (raw w D) S) (avg w r) (avg w u) := by
  intro z k hk
  exact random_raw (Plain.inputs m q h S bits z) (pos z)
    (Nat.mul_pos (pn z) (Nat.pow_pos (by decide : 0 < 2))) rfl
    (fun i b ↦ D i.val b z k) _ _ (fun i ↦ bound i.val z k hk)

abbrev Derived (P : Nat → Suite) (bits m q h L : Nat → Nat) :=
  Bool → Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
    (fun z ↦ L z * Wide.budget q z)

def flex (w : Nat → Nat) (D : Nat → Derived P bits m q h L) :
    Derived P bits m q h (product w L) :=
  fun b z k ↦ collect fun i : Fin (w z) ↦ D i.val b z k

noncomputable def flexTerm (D : Derived P bits m q h L)
    (S : ∀ z, Sources (P z) Unit) (b : Bool) : Amount :=
  fun z k ↦ flexDelta (Plain.inputs m q h S bits z) (D b z k)

theorem flex_estimate (D : Nat → Derived P bits m q h (Phase.width bits q N B))
    (pos : ∀ z, 0 < w z) (pn : ∀ z, 0 < N z)
    (bound : ∀ i, Auto.Estimate N q h B a (flexTerm (D i) S) (r i) (u i)) :
    Auto.Estimate N q h B a (flexTerm (flex w D) S) (avg w r) (avg w u) := by
  intro z k hk
  exact random_flex (Plain.inputs m q h S bits z) (pos z)
    (Nat.mul_pos (pn z) (Nat.pow_pos (by decide : 0 < 2))) rfl
    (fun i b ↦ D i.val b z k) _ _ (fun i ↦ bound i.val z k hk)

end Proofs.BeeKEM.Security.Live.Phase.Randomize
