module

public import Proofs.BeeKEM.Security.OraclePaperCodec

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Paper

open MeasureTheory IdealSecret
open scoped ENNReal
open Cost (Tick)
open RandomBits (Program)
open Atomic (Key Cipher keyCost cipherCost)

open Batch.Path (Sources)
open RandomBits (keyGap cipherGap)

theorem encode_gap {A B X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure Y} (p : Program A) (f : A → B) (g : X → Y)
    (a : Bool → A → X → Bool) (b : Bool → B → Y → Bool)
    (mp : MeasurePreserving g μ ν) (eq : ∀ c t x, b t (f c) (g x) = a t c x) :
    (encodeProgram f p).gap ν b = p.gap μ a := by
  have law := (MeasurePreserving.id (uniform p.width)).prod mp
  have each (t : Bool) :
      ((uniform p.width).prod ν).real {y | (encodeProgram f p).run (b t) y = true} =
      ((uniform p.width).prod μ).real {x | p.run (a t) x = true} := by
    rw [← law.measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
    apply congrArg (Measure.real _)
    ext x
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,Program.run,encodeProgram,Tick.map,Prod.map,id_eq]
    cases (p.read x.1).value <;> simp [eq]
  exact congrArg abs (congrArg₂ (· - ·) (each true) (each false))

namespace Codec

variable {P : Suite} {n : Nat} (C : Codec P n)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.SK] [MeasurableSingletonClass P.SK]
    (S : Sources P Unit)

omit [MeasurableSpace P.DK] [MeasurableSpace P.Coins] in
theorem pair_measurable : Measurable C.pair :=
  measurable_fst.prodMk ((measurable_of_countable C.write).comp measurable_snd)

noncomputable def supply : Sources C.wire Unit where
  root := (S.pairs.map Prod.fst).prod (S.pairs.map C.pair)
  side := Measure.dirac ()
  pairs := S.pairs.map C.pair
  keys := uniform n
  coins := S.coins
  root_prob := by
    have : IsProbabilityMeasure (S.pairs.map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (S.pairs.map C.pair) :=
      (Measure.isProbabilityMeasure_map_iff C.pair_measurable.aemeasurable).mpr inferInstance
    infer_instance
  side_prob := inferInstance
  pairs_prob := (Measure.isProbabilityMeasure_map_iff C.pair_measurable.aemeasurable).mpr inferInstance
  keys_prob := inferInstance
  coins_prob := inferInstance

theorem pair_preserving : MeasurePreserving C.pair S.pairs (C.supply S).pairs :=
  ⟨C.pair_measurable,rfl⟩

theorem shared_gap [Countable P.PK] [MeasurableSingletonClass P.PK]
    (law : MeasurePreserving C.key S.keys (uniform n)) (p : Program (Key P)) :
    keyGap (C.supply S).pairs (C.supply S).keys (encodeProgram C.shared p) =
      keyGap S.pairs S.keys p :=
  encode_gap p C.shared _ _ _ (((C.pair_preserving S).prod (C.pair_preserving S)).prod law)
    C.shared_run

theorem encrypted_gap [Countable P.Coins] [MeasurableSingletonClass P.Coins]
    (law : MeasurePreserving C.key S.keys (uniform n)) (p : Program (Cipher P)) :
    cipherGap (P := C.wire) (C.supply S).keys (C.supply S).coins
      (encodeProgram C.encrypted p) = cipherGap (P := P) S.keys S.coins p :=
  encode_gap p C.encrypted _ _ _ (law.prod (MeasurePreserving.id _)) C.encrypted_run

end Codec

end Proofs.BeeKEM.Security.Oracle.Paper
