module

public import Proofs.BeeKEM.Security.PhaseLearningRecords

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {bits : Nat → Nat}

variable {m q h N w p t : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}

abbrev Drawers (P : Nat → Suite) (m q h w : Nat → Nat) :=
  ∀ z, Fin (w z) → Draw (P z) (m z) (q z) (h z)

def widthOf (bits q w : Nat → Nat) := fun z ↦ w z * 2^(bits z*(q z+1))

theorem width_pos (bits q : Nat → Nat) (pos : ∀ z, 0 < w z) (z : Nat) :
    0 < widthOf bits q w z :=
  Nat.mul_pos (pos z) (by positivity)

section One

variable {Ω : Type} {n W Q : Nat}

def sample (X : Fin W → Ω) (i : Seed n W Q) : Coins Ω (Bits n) :=
  let z := ticket n W Q i
  (X z.1, cat z.2 (fun _ _ ↦ false))

end One

def records (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (X : Drawers P m q h w) :
    Records bits m q N (widthOf bits q w) :=
  fun z k d i ↦ Pack.Block.ideal k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
    (fun t ↦ stage (J z) k d (A z t)) (sample (Q := q z+1) (X z) i)

end Proofs.BeeKEM.Security.Live.Phase.Learning
