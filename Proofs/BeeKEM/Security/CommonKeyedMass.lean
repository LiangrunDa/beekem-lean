module

public import Proofs.BeeKEM.Security.CommonKeyedProgram
public import Proofs.BeeKEM.Security.CommonPackAggregate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

open Neighborhood (Coord)

theorem equal_rates {Ω : Type} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Fin B → Ω → Bool) (G : Fin L → Ω → Bool)
    (eq : ∀ᵐ ω ∂μ, ∑ i, bit (F i ω) = ∑ r, bit (G r ω)) :
    ∑ i, μ.real {ω | F i ω = true} = ∑ r, μ.real {ω | G r ω = true} := by
  rw [integrate,integrate]
  exact integral_congr_ae eq

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable (W : Fin L → Mask m q) (k : Nat) (R : Decoder P n m q h L B)
    (hh : 0 < h) (fill : P.SK) (pad : Bits n) (S : Sources P Unit)
    (j : Slot q) (b : Bool) {K : Keys P} (v : Two.Consistent S K)

local notation "T" => Plain.supply S n m q h

include v

theorem raw_mass (C : Fin L → Table P m q h → Component m q)
    {e : P.SK ↪ Bits n} {A : Player P n m}
    (ok : Conforms R (active W (fun r _ ↦ C r) k hh (plain e) fill (fun _ ↦ A) pad)) (c : Nat) :
    ∑ i, (original W (fun r _ ↦ C r) k R hh fill pad e A i j b).prob T c =
      ∑ r, (Route.Visible.rawCells (C r) (read (W r)) hh e fill k A pad j b).prob T c := by
  let _ : Countable (Plain.Trial P n m q h) := Route.rawCount
  let _ : MeasurableSingletonClass (Plain.Trial P n m q h) := Route.rawMeas
  refine equal_rates (Raw.samples T n h (count m q h))
    (fun i ↦ (original W (fun r _ ↦ C r) k R hh fill pad e A i j b).run c)
    (fun r ↦ (Route.Visible.rawCells (C r) (read (W r)) hh e fill k A pad j b).run c) ?_
  refine ((Plain.side_preserving S n m q h).quasiMeasurePreserving.ae
    (reserve_agrees S v)).mono fun w clean ↦ ?_
  let z := Input.mk w.1.2 w.1.1.1.2 (Derived.tags w.1.1.1.2.1.1.1)
    (Batch.Path.frames fill w.1.1.1.1.1.2 (Batch.Pool.place fill w.1.2 w.1.1.2) c)
    (fun l ↦ if l.val < c then w.2 l else e (w.1.1.2 l).1.2)
  exact ok.complete.total j b z clean

theorem flex_mass (C : Panels P m q h L)
    {enc : P.DK → Bits n} {A : Derived.Tagged P n m q}
    (ok : Conforms R (active W C k hh (derived enc) fill A pad)) (c : Nat) :
    ∑ i, (exported W C k R hh fill pad enc A i j b).prob T c =
      ∑ r, (Route.Visible.flexCells (Function.uncurry (C r)) (send (W r))
        hh enc fill k A pad j b).prob T c := by
  let _ : Countable (FlexTrial P n m q h) := Route.flexCount
  let _ : MeasurableSingletonClass (FlexTrial P n m q h) := Route.flexMeas
  refine equal_rates (Flex.samples T n h (count m q h))
    (fun i ↦ (exported W C k R hh fill pad enc A i j b).run c)
    (fun r ↦ (Route.Visible.flexCells (Function.uncurry (C r)) (send (W r))
      hh enc fill k A pad j b).run c) ?_
  refine ((sideFlex_preserving S n m q h).quasiMeasurePreserving.ae
    (reserve_agrees S v)).mono fun w clean ↦ ?_
  let z := Input.mk w.1.2 w.1.1.1.2
    (Function.update (Derived.tags w.1.1.1.2.1.1.1) j w.1.1.1.1.1.1)
    (Batch.Path.frames fill w.1.1.1.1.1.2 (Batch.Pool.place fill w.1.2 w.1.1.2) c)
    (enc ∘ (fun l ↦ if l.val < c then w.2 l else P.share w.1.1.1.1.1.1 (w.1.1.2 l).1.2))
  exact ok.complete.total j b z clean

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed
