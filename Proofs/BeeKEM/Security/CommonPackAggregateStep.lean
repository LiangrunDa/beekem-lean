module

public import Proofs.BeeKEM.Security.CommonPackAggregate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

namespace Components

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (J : Fin L → Component m q) (k : Nat) (R : Decoder P n m q h L B)
    (hh : 0 < h) (fill : P.SK) (pad : Bits n) {K : Keys P} {S : Sources P Unit}
    (v : Two.Consistent S K) (j : Slot q) (b : Bool)

local notation "T" => Plain.supply S n m q h

theorem idle (g : MapKey P n) (A : Derived.Tagged P n m q) {r : Fin L}
    (off : (J r).mask.row j = false) :
    prob (J r) hh g fill k A pad S j.val b =
      prob (J r) hh g fill k A pad S (j.val+1) b := by
  unfold prob
  simp_rw [idle_run (J r) hh g fill k A pad j off b _ (j.val+1) (by omega)]

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
include v

theorem raw_step {e : P.SK ↪ Bits n} {A : Player P n m}
    (ok : Conforms R (active J k hh (plain e) fill (fun _ ↦ A) pad)) :
    let p := fun r ↦ prob (J r) hh (plain e) fill k (fun _ ↦ A) pad S
    let D := original J k R hh fill pad e A
    ∑ r, (p r j.val b - p r (j.val+1) b) = ∑ i, ((D i j b).prob T 0 - (D i j b).prob T h) := by
  intro p D
  rw [Finset.sum_sub_distrib (s := (Finset.univ : Finset (Fin B)))]
  unfold D
  rw [raw_mass J k R hh fill pad S j b v ok, raw_mass J k R hh fill pad S j b v ok,
    ← Finset.sum_sub_distrib]
  unfold p
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  cases on : (J r).mask.row j with
  | true =>
    obtain ⟨a,c⟩ := Common.raw_step (J r) hh e fill k A pad j b v
    exact congrArg₂ (· - ·) a c
  | false =>
    rw [idle J k hh fill pad j b (plain e) (fun _ ↦ A) on, sub_self]
    simp only [Bool.false_eq_true, ↓reduceIte, sub_self]

theorem flex_step {enc : P.DK → Bits n} {A : Derived.Tagged P n m q}
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (ok : Conforms R (active J k hh (derived enc) fill A pad)) :
    let p := fun r ↦ prob (J r) hh (derived enc) fill k A pad S
    let D := exported J k R hh fill pad enc A
    ∑ r, (p r j.val b - p r (j.val+1) b) = ∑ i, ((D i j b).prob T 0 - (D i j b).prob T h) := by
  intro p D
  rw [Finset.sum_sub_distrib (s := (Finset.univ : Finset (Fin B)))]
  unfold D
  rw [flex_mass J k R hh fill pad S j b v ok, flex_mass J k R hh fill pad S j b v ok,
    ← Finset.sum_sub_distrib]
  unfold p
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  cases on : (J r).mask.row j with
  | true =>
    obtain ⟨a,c⟩ := Common.flex_step (J r) hh enc fill k A pad j b v uniformKey
    exact congrArg₂ (· - ·) a c
  | false =>
    rw [idle J k hh fill pad j b (derived enc) A on, sub_self]
    simp only [Bool.false_eq_true, ↓reduceIte, sub_self]

end Components

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
