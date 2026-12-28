module

public import Proofs.BeeKEM.Security.CommonPackProgram
public import Proofs.BeeKEM.Security.CommonPackAggregate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
variable (J : Design m q k L M) (R : Decoder P n m q h L B)
    (hh : 0 < h) (fill : P.SK) (pad : Bits n) (S : Sources P Unit)
    (j : Slot q) (b : Bool)

local notation "T" => Plain.supply S n m q h

theorem raw_mass {e : P.SK ↪ Bits n} {A : Player P n m}
    {K : Keys P} (v : Two.Consistent S K)
    (ok : Conforms R (active J hh (plain e) fill (fun _ ↦ A) pad)) (c : Nat) :
    ∑ i, (original J R hh fill pad e A i j b).prob T c =
      ∑ r, if (J.mask r).row j then (rawSet J hh e fill A pad r j b).prob T c else 0 :=
  Components.raw_mass (cell J) k R hh fill pad S j b v ok c

theorem flex_mass {enc : P.DK → Bits n} {A : Derived.Tagged P n m q}
    {K : Keys P} (v : Two.Consistent S K)
    (ok : Conforms R (active J hh (derived enc) fill A pad)) (c : Nat) :
    ∑ i, (exported J R hh fill pad enc A i j b).prob T c =
      ∑ r, if (J.mask r).row j then (flexSet J hh enc fill A pad r j b).prob T c else 0 :=
  Components.flex_mass (cell J) k R hh fill pad S j b v ok c

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
