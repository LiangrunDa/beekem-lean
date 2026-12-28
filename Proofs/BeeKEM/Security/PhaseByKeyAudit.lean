module

public import Proofs.BeeKEM.Security.PhaseByKeyAverage
public import Proofs.BeeKEM.Security.PhaseFilter

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.ByKey

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable {m q h N B : Nat → Nat}

open Pack.Keyed (Policy)

abbrev Audit (bits q N : Nat → Nat) :=
  ∀ z, Nat → Seed (bits z) (N z) (q z+1) → Bool

variable (J : Cuts q N)

theorem reads_all (U : Tagged P bits m q h N B) (A : Derived.Actors P bits m q)
    (full : ∀ z k d t, (U z k d t).use = Common.all (m z)) :
    Reads J U A := by
  intro z k _ d t
  simp only [full, Common.all, eq_self]
  exact Public.Reads.all _

namespace Audit

variable (C : Audit bits q N)

def rawTests (U : Original P bits m q h N B) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (A : Actors P bits m) (coverage : Bool) :
    Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ Phase.width bits q N B z * Wide.budget q z) :=
  fun z k ↦ collect fun d : Seed (bits z) (N z) (q z+1) ↦
    filtered (C z k d) ((U z k d).original (hh z) (fill z) k (pad z) (e z) (stage (J z) k d (A z))) coverage

def flexTests (U : Tagged P bits m q h N B) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (A : Derived.Actors P bits m q) (coverage : Bool) :
    Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ Phase.width bits q N B z * Wide.budget q z) :=
  fun z k ↦ collect fun d : Seed (bits z) (N z) (q z+1) ↦
    filtered (C z k d) (Policy.exported (U z k d) (hh z) (fill z) k (pad z) (e z) (enc z)
      (fun t ↦ stage (J z) k d (A z t))) coverage

end Audit

end Proofs.BeeKEM.Security.Live.Phase.ByKey
