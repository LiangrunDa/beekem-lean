module

public import Proofs.BeeKEM.Security.CommonPackSum
public import Proofs.BeeKEM.Security.CommonPackAggregateStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (J : Design m q k L M) (R : Decoder P n m q h L B)
    (hh : 0 < h) (fill : P.SK) (pad : Bits n) {K : Keys P} {S : Sources P Unit}
    (v : Two.Consistent S K) (j : Slot q) (b : Bool)

local notation "T" => Plain.supply S n m q h

theorem idle (g : MapKey P n) (A : Derived.Tagged P n m q) {r : Fin L}
    (off : (J.mask r).row j = false) :
    prob (cell J r) hh g fill k A pad S j.val b =
      prob (cell J r) hh g fill k A pad S (j.val+1) b := by
  unfold prob
  simp_rw [idle_run (cell J r) hh g fill k A pad j off b _ (j.val+1) (by omega)]

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
include v

theorem raw_step {e : P.SK ↪ Bits n} {A : Player P n m}
    (ok : Conforms R (active J hh (plain e) fill (fun _ ↦ A) pad)) :
    let p := fun r ↦ prob (cell J r) hh (plain e) fill k (fun _ ↦ A) pad S
    let D := original J R hh fill pad e A
    ∑ r, (p r j.val b - p r (j.val+1) b) = ∑ i, ((D i j b).prob T 0 - (D i j b).prob T h) :=
  Components.raw_step (cell J) k R hh fill pad v j b ok

theorem flex_step {enc : P.DK → Bits n} {A : Derived.Tagged P n m q}
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (ok : Conforms R (active J hh (derived enc) fill A pad)) :
    let p := fun r ↦ prob (cell J r) hh (derived enc) fill k A pad S
    let D := exported J R hh fill pad enc A
    ∑ r, (p r j.val b - p r (j.val+1) b) = ∑ i, ((D i j b).prob T 0 - (D i j b).prob T h) :=
  Components.flex_step (cell J) k R hh fill pad v j b uniformKey ok

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
