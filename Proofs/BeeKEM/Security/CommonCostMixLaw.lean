module

public import Proofs.BeeKEM.Security.CommonCostMixPolicy
public import Proofs.BeeKEM.Security.OracleSingleCostLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile.Selected

open MeasureTheory IdealSecret
open Cost (Tick)
open Oracle.OneKey.Meter (Input)
open Oracle.Single.Meter (serve)
open _root_.Proofs.BeeKEM.Security.Batch

variable {P : Suite} {W : Type} {n q h N w L p : Nat}

def dispatch (x : Random w L q h) (run : Flex.Machine.Address → Tick Bool) : Tick Bool :=
  let a := address x
  let z := run a.value
  ⟨z.value,a.steps+z.steps⟩

theorem dispatch_steps {b : Nat} (x : Random w L q h) (run : Flex.Machine.Address → Tick Bool)
    (cost : ∀ a, (run a).steps ≤ b) :
    (dispatch x run).steps ≤ samplePrice w L + b :=
  Nat.add_le_add (address_steps x) (cost _)

namespace RunRaw

open Raw

variable {D : Raw.Cells P W n h N (w^L*(L*(q+1)))}
    (V : Raw.Machine.Code D) (x : Random w L q h) (i : Nat)

def key (t : Batch.Tape P (Raw.Private P W n h N) N) (y : Input P) : Tick Bool :=
  dispatch x fun a ↦ Raw.Machine.queryOne V a i t y

def cipher (t : Oracle.CipherSample P (Raw.Private P W n h N) N)
    (send : P.SK → P.SK → P.CT) : Tick Bool :=
  dispatch x fun a ↦ serve (Raw.Machine.queryCipher V a i t) send

theorem key_steps (budget : Raw.Machine.Limited V p)
    (t : Batch.Tape P (Raw.Private P W n h N) N) (y : Input P) :
    (key V x i t y).steps ≤ samplePrice w L +
      (Raw.Machine.limit h N p + Oracle.OneKey.Meter.overhead N) :=
  dispatch_steps _ _ fun a ↦ Raw.Machine.queryOne_steps V a i t y budget

theorem cipher_steps (budget : Raw.Machine.Limited V p)
    (t : Oracle.CipherSample P (Raw.Private P W n h N) N) (send : P.SK → P.SK → P.CT) :
    (cipher V x i t send).steps ≤ samplePrice w L +
      (Raw.Machine.limit h N p + Oracle.Single.Meter.overhead N) :=
  dispatch_steps _ _ fun a ↦ Raw.Machine.queryCipher_steps V a i t budget send

theorem legal (t : Oracle.CipherSample P (Raw.Private P W n h N) N)
    (len : P.SK → Nat) (fixed : ∀ l r, len l = len r) :
    ∀ l r f, (Raw.Machine.queryCipher V (address x).value i t).value = .ask l r f →
      len l = len r :=
  Raw.Machine.queryCipher_legal V _ i t len fixed

def reveal (o : Root.Output P n) (s : Raw.Side P W n h N) : Tick Bool :=
  dispatch x fun a ↦ Raw.Machine.out V o (a,s)

theorem reveal_steps (budget : Raw.Machine.Limited V p)
    (o : Root.Output P n) (s : Raw.Side P W n h N) :
    (reveal V x o s).steps ≤ samplePrice w L + Raw.Machine.limit h N p :=
  dispatch_steps _ _ fun a ↦ Raw.Machine.out_steps budget o (a,s)

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] [Countable W] [MeasurableSingletonClass W]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    (S : Batch.Path.Sources P W) (hw : 0 < w) (hl : 0 < L) (hh : 0 < h)

include hw hl hh

theorem key_law (b : Bool) :
    ((law w L q h).prod ((Position.draw N).prod
      (Oracle.OneKey.samples (own S n h N) S.pairs S.keys S.coins N))).real
      {u | (key V u.1 u.2.1 u.2.2.1
        (Oracle.OneKey.Meter.challenge (P := P) b u.2.2.2)).value = true} =
      ((Raw.nike D).translate (fun C ↦ Oracle.OneKey.compile C N)).prob
        (Oracle.OneKey.prob (own S n h N) S.pairs S.keys S.coins) b :=
  (sample_event (q := q) (F := Raw.Machine.oneExperiment V b)
    hw hl hh (measurable_of_countable _)).trans (Raw.Machine.oneExperiment_law V S b)

theorem cipher_law (b : Bool) :
    ((law w L q h).prod ((Position.draw N).prod
      (Oracle.Single.samples (own S n h N) S.pairs S.keys S.coins N))).real
      {u | (cipher V u.1 u.2.1 u.2.2.1
        (Oracle.Single.Meter.challenge (P := P) b u.2.2.2.1 u.2.2.2.2)).value = true} =
      ((Raw.se D).translate (fun C ↦ Oracle.Single.compile C N)).prob
        (Oracle.Single.prob (own S n h N) S.pairs S.keys S.coins) b :=
  (sample_event (q := q) (F := Raw.Machine.singleExperiment V b)
    hw hl hh (measurable_of_countable _)).trans (Raw.Machine.singleExperiment_law V S b)

theorem reveal_law (e : P.SK ↪ Bits n) (same : ∀ j b, (D j b).encode = e) (b : Bool) :
    ((Root.outputLaw S.root e b).prod ((law w L q h).prod (Raw.side S n h N))).real
      {u | (reveal V u.2.1 u.1 u.2.2).value = true} = Raw.testOut D S b := by
  have : SFinite (law w L q h) := by rw [law_eq]; infer_instance
  have : IsProbabilityMeasure (Root.outputLaw S.root e b) := by
    unfold Root.outputLaw
    infer_instance
  let call := {u : Root.Output P n × Raw.PublicTape P W n h N |
    (Raw.Machine.out V u.1 u.2).value = true}
  have eq := (MeasurePreserving.id (Root.outputLaw S.root e b)).prod
    ((address_law (q := q) hw hl hh).prod (MeasurePreserving.id (Raw.side S n h N)))
  exact (eq.measureReal_preimage (Set.to_countable call).measurableSet.nullMeasurableSet).trans
    (congrFun (Raw.Machine.out_law V S same) b)

omit hw hl hh in
theorem price_poly {w L h N p unit : Nat → Nat} (pw : Lottery.Short w) (pl : PolyBound L)
    (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound unit) :
    PolyBound (fun z ↦ (samplePrice (w z) (L z) +
      (Raw.Machine.limit (h z) (N z) (p z) + Oracle.OneKey.Meter.overhead (N z))) * (unit z+1)) ∧
    PolyBound (fun z ↦ (samplePrice (w z) (L z) +
      (Raw.Machine.limit (h z) (N z) (p z) + Oracle.Single.Meter.overhead (N z))) * (unit z+1)) ∧
    PolyBound (fun z ↦ (samplePrice (w z) (L z) +
      (Raw.Machine.limit (h z) (N z) (p z))) * (unit z+1)) :=
  let choose := sample_poly pw pl
  let body := Raw.Machine.limit_poly ph pn pp
  let pay := pu.add (PolyBound.const 1)
  ⟨(choose.add (body.add (Oracle.OneKey.Meter.overhead_poly pn))).mul pay,
    (choose.add (body.add (Oracle.Single.Meter.overhead_poly pn))).mul pay,
    (choose.add body).mul pay⟩

end RunRaw

namespace RunFlex

open Flex

variable {D : Flex.Cells P W n h N (w^L*(L*(q+1)))}
    (V : Flex.Machine.Code D) (x : Random w L q h) (i : Nat)

def key (t : Batch.Tape P (Flex.Private P W n h N) (N+1)) (y : Input P) : Tick Bool :=
  dispatch x fun a ↦ Flex.Machine.queryOne V a i t y

def cipher (t : Oracle.CipherSample P (Flex.Private P W n h N) N)
    (send : P.SK → P.SK → P.CT) : Tick Bool :=
  dispatch x fun a ↦ serve (Flex.Machine.queryCipher V a i t) send

theorem key_steps (budget : Flex.Machine.Limited V p)
    (t : Batch.Tape P (Flex.Private P W n h N) (N+1)) (y : Input P) :
    (key V x i t y).steps ≤ samplePrice w L +
      (Flex.Machine.limit h N p + Oracle.OneKey.Meter.overhead (N+1)) :=
  dispatch_steps _ _ fun a ↦ Flex.Machine.queryOne_steps V a i t y budget

theorem cipher_steps (budget : Flex.Machine.Limited V p)
    (t : Oracle.CipherSample P (Flex.Private P W n h N) N) (send : P.SK → P.SK → P.CT) :
    (cipher V x i t send).steps ≤ samplePrice w L +
      (Flex.Machine.limit h N p + Oracle.Single.Meter.overhead N) :=
  dispatch_steps _ _ fun a ↦ Flex.Machine.queryCipher_steps V a i t budget send

theorem legal (t : Oracle.CipherSample P (Flex.Private P W n h N) N)
    (len : P.SK → Nat) (fixed : ∀ l r, len l = len r) :
    ∀ l r f, (Flex.Machine.queryCipher V (address x).value i t).value = .ask l r f →
      len l = len r :=
  Flex.Machine.queryCipher_legal V _ i t len fixed

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] [Countable W] [MeasurableSingletonClass W]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    (S : Batch.Path.Sources P W) (hw : 0 < w) (hl : 0 < L) (hh : 0 < h)

include hw hl hh

theorem key_law (b : Bool) :
    ((law w L q h).prod ((Position.draw (N+1)).prod
      (Oracle.OneKey.samples (own S n h N) S.pairs S.keys S.coins (N+1)))).real
      {u | (key V u.1 u.2.1 u.2.2.1
        (Oracle.OneKey.Meter.challenge (P := P) b u.2.2.2)).value = true} =
      ((Flex.nike D).translate (fun C ↦ Oracle.OneKey.compile C (N+1))).prob
        (Oracle.OneKey.prob (own S n h N) S.pairs S.keys S.coins) b :=
  (sample_event (q := q) (F := Flex.Machine.oneExperiment V b)
    hw hl hh (measurable_of_countable _)).trans (Flex.Machine.oneExperiment_law V S b)

theorem cipher_law (b : Bool) :
    ((law w L q h).prod ((Position.draw N).prod
      (Oracle.Single.samples (own S n h N) S.pairs S.keys S.coins N))).real
      {u | (cipher V u.1 u.2.1 u.2.2.1
        (Oracle.Single.Meter.challenge (P := P) b u.2.2.2.1 u.2.2.2.2)).value = true} =
      ((Flex.se D).translate (fun C ↦ Oracle.Single.compile C N)).prob
        (Oracle.Single.prob (own S n h N) S.pairs S.keys S.coins) b :=
  (sample_event (q := q) (F := Flex.Machine.singleExperiment V b)
    hw hl hh (measurable_of_countable _)).trans (Flex.Machine.singleExperiment_law V S b)

omit hw hl hh in
theorem price_poly {w L h N p unit : Nat → Nat} (pw : Lottery.Short w) (pl : PolyBound L)
    (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound unit) :
    PolyBound (fun z ↦ (samplePrice (w z) (L z) +
      (Flex.Machine.limit (h z) (N z) (p z) + Oracle.OneKey.Meter.overhead (N z+1))) * (unit z+1)) ∧
    PolyBound (fun z ↦ (samplePrice (w z) (L z) +
      (Flex.Machine.limit (h z) (N z) (p z) + Oracle.Single.Meter.overhead (N z))) * (unit z+1)) :=
  let choose := sample_poly pw pl
  let body := Flex.Machine.limit_poly ph pn pp
  let pay := pu.add (PolyBound.const 1)
  ⟨(choose.add (body.add (Oracle.OneKey.Meter.overhead_poly (pn.add (PolyBound.const 1))))).mul pay,
    (choose.add (body.add (Oracle.Single.Meter.overhead_poly pn))).mul pay⟩

end RunFlex

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile.Selected
