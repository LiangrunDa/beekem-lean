module

public import Proofs.BeeKEM.Security.PhaseRepeatedChain
public import Proofs.BeeKEM.Security.VaryProtocol

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}
namespace Series

open MeasureTheory Wide Wide.Select Wide.Select.Common Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {n l r d : Nat → Nat}

abbrev people (l : Nat → Nat) := positive l

abbrev queries (l r d : Nat → Nat) (z : Nat) :=
  Cycles.budget (l z) (chain (r z) (d z+1))

abbrev levels (l r d : Nat → Nat) := Varying.height (queries l r d)

abbrev depth (l r d : Nat → Nat) : ∀ z, 0 < levels l r d z :=
  Varying.positive _

abbrev family (P : Nat → Suite) (n l r d : Nat → Nat) : Wide.Actors P (positive n) (people l) :=
  fun z ↦ All.stage (l z) (chain (r z) (d z+1))

abbrev tagged (P : Nat → Suite) (n l r d : Nat → Nat) :
    Derived.Actors P (positive n) (people l) (queries l r d) :=
  fun z _ ↦ family P n l r d z

abbrev list (l r d : Nat → Nat) := menus (people l) (queries l r d) l
abbrev slots (l r d : Nat → Nat) := Wide.budget (queries l r d)
abbrev parts (l r d : Nat → Nat) : Auto.Cuts (queries l r d) (slots l r d) :=
  fun z ↦ Partition.singles (queries l r d z)
abbrev raw (P : Nat → Suite) (n l r d : Nat → Nat) :
    Auto.Basic P (fun _ ↦ Unit) (positive n) (people l) (queries l r d) (slots l r d)
      (slots l r d) := Auto.frozen (list l r d)
abbrev flex (P : Nat → Suite) (n l r d : Nat → Nat) :
    Auto.Tagged P (fun _ ↦ Unit) (positive n) (people l) (queries l r d) (slots l r d)
      (slots l r d) := Auto.frozen (list l r d)

theorem queries_poly (pl : PolyBound l) (pr : PolyBound r) (pd : PolyBound d) :
    PolyBound (queries l r d) :=
  chain_poly pl pr (pd.add (PolyBound.const 1))

theorem levels_poly (pl : PolyBound l) (pr : PolyBound r) (pd : PolyBound d) :
    PolyBound (levels l r d) := Varying.poly_height (queries_poly pl pr pd)

theorem slots_poly (pl : PolyBound l) (pr : PolyBound r) (pd : PolyBound d) :
    PolyBound (slots l r d) := (queries_poly pl pr pd).add (PolyBound.const 1)

theorem limit (z : Nat) : Game.QueryBound (family P n l r d z) (queries l r d z + 1) :=
  (All.bound _ _).mono (Nat.le_succ _)

theorem one_bit (z : Nat) : ReadsEach (family P n l r d z) 1 :=
  (All.shape _ _).reads

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (positive n z))
    (S : ∀ z, Sources (P z) Unit)

theorem rare (f : ∀ z, Transform
    (Draw (P z) (people l z) (queries l r d z) (levels l r d z)) (positive n z)) :
    Auto.RareError (parts l r d) (flex P n l r d) (depth l r d) K e S f (tagged P n l r d) :=
  Cycles.frozen_rare _ _ _ _ _ _ (fun _ _ ↦ All.shape _ _)

theorem raw_rare (l r d : Nat → Nat) :
    Auto.RareError (parts l r d) (Auto.lift (raw P n l r d)) (depth l r d) K e S
      (fun _ ↦ Data.unchanged) (fun z _ ↦ family P n l r d z) :=
  rare K e S (l := l) (r := r) (d := d) (fun _ ↦ Data.unchanged)

theorem flex_rare (l r d : Nat → Nat) (enc : ∀ z, (P z).DK → Bits (positive n z))
    (decode : ∀ z, Bits (positive n z) → (P z).SK) :
    Auto.RareError (parts l r d) (flex P n l r d) (depth l r d) K e S
      (fun z ↦ Derived.transform (enc z) (decode z)) (tagged P n l r d) :=
  rare K e S _

end Series
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
