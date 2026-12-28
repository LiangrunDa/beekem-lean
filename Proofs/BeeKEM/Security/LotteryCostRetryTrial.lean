module

public import Proofs.BeeKEM.Security.LotteryCostRetryMean

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile

open MeasureTheory IdealSecret Position Batch.Path
open Cost (Tick)
open AddressSampler (finite)
open Meter.Actor (Tagged select)
open Audit (allClear allClear_value allClear_steps allClearBound allClear_poly)
open Audit.Honest (transcript record_log record_steps record_law)

abbrev Session (P : Suite) (m n q h : Nat) := Draw P m q h × Prefix (Bits n) (q+1)

variable {σ : Type} {P : Suite} {n m q h u L p r : Nat}
    (hh : 0 < h) (fill : P.SK) (g : MapKey P n) (pad : Bits n)
    (A : Tagged P m n q σ) (k : Nat)

def record (b : Bool) (x : Session P m n q h) :=
  (transcript hh fill g pad A k x.1 x.2 (fun _ ↦ b)).value

def trialBound (m q h L p r : Nat) :=
  p + Audit.Honest.cost m q h r +
    (allClearBound m q + (coveredBound m q L + 1) + 1) + 4

theorem trial_poly {m q h L p r : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (pp : PolyBound p) (pr : PolyBound r) :
    PolyBound (fun z ↦ trialBound (m z) (q z) (h z) (L z) (p z) (r z)) :=
  let one := PolyBound.const 1
  let flag := ((allClear_poly pm pq).add ((covered_poly pm pq pl).add one)).add one
  ((pp.add (Audit.Honest.cost_poly pm pq ph pr)).add flag).add (PolyBound.const 4)

noncomputable abbrev sessions [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] (S : Sources P Unit) (m n q h : Nat) :
    Measure (Session P m n q h) :=
  (draws S m q h).prod (block (uniform n) (q+1))

namespace Program

variable {J : Menus m q u L} (V : Program J)

def trial (b : Bool) (s : Fin u) (x : Session P m n q h) : Tick Bool :=
  let menu := V.fetch s
  let tr := transcript hh fill g pad A k x.1 x.2 (fun _ ↦ b)
  let flag := (allClear q k tr.value).both ((covered menu.value k tr.value).map Bool.not)
  ⟨flag.value, menu.steps + tr.steps + flag.steps + 4⟩

theorem trial_iff (b : Bool) (s : Fin u) (x : Session P m n q h) :
    (V.trial hh fill g pad A k b s x).value = true ↔ extra k (record hh fill g pad A k b x) (J s) := by
  simp only [trial, Tick.both_true, Tick.map, allClear_value, covered_value, Bool.not_eq_true',
    V.correct, record, extra]

theorem trial_steps (fee : V.Within p) (actor : Meter.Actor.Fits A r)
    (b : Bool) (s : Fin u) (x : Session P m n q h) :
    (V.trial hh fill g pad A k b s x).steps ≤ trialBound m q h L p r := by
  obtain ⟨len, views⟩ := record_log hh fill g pad A k x.1 x.2 (fun _ ↦ b)
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add (Nat.add_le_add (fee s)
    (record_steps hh fill g pad A k actor x.1 x.2 (fun _ ↦ b)))
  apply Nat.add_le_add_right _ 1
  exact Nat.add_le_add (allClear_steps k q _ len views)
    (Nat.add_le_add_right (covered_steps _ k _ len views) 1)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] (S : Sources P Unit)

noncomputable def rate (b : Bool) : ℝ :=
  ((finite (Fin u)).prod (sessions S m n q h)).real
    {x | (V.trial hh fill g pad A k b x.1 x.2).value = true}

theorem nonneg (b : Bool) : 0 ≤ V.rate hh fill g pad A k S b := measureReal_nonneg

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem rate_eq (b : Bool) :
    V.rate hh fill g pad A k S b = mean (fun s ↦ (sessions S m n q h).real
      {x | extra k (record hh fill g pad A k b x) (J s)}) := by
  rw [rate, average_prob _ (Set.to_countable _).measurableSet]
  simp only [Set.preimage_ofPred_eq, trial_iff]

variable {K : Keys P} {e : P.SK ↪ Bits n} {f : Transform (Draw P m q h) n}
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h) (go : Matches g e f)

include v room go

theorem missed_eq (B : Menu m q L) (b : Bool) :
    Residual.missed (screen B k) hh K e f S (select A) k b =
      Residual.missed (clear q k) hh K e f S (select A) k b +
      (sessions S m n q h).real {x | extra k (record hh fill g pad A k b x) B} := by
  let tr := record hh fill g pad A k b
  let left := {x | Residual.outside (clear q k) k (tr x)}
  let right := {x | extra k (tr x) B}
  have dis : Disjoint left right := Set.disjoint_left.mpr fun _ h z ↦
    Bool.false_ne_true (h.2.symm.trans z.1)
  have law (rule : Residual.Rule m) :
      Residual.missed rule hh K e f S (select A) k b =
        (sessions S m n q h).real {x | Residual.outside rule k (tr x)} :=
    (record_law hh fill g pad A k S v room go (fun _ ↦ b) (Residual.outside rule k)).symm
  rw [law, law, ← measureReal_union dis (Set.to_countable right).measurableSet]
  exact congrArg (Measure.real _) (Set.ext fun x ↦ screen_split k B (tr x))

theorem mean_eq (pos : 0 < u) (b : Bool) :
    mean (fun s ↦ Residual.missed (screen (J s) k) hh K e f S (select A) k b) =
      Residual.missed (clear q k) hh K e f S (select A) k b +
      V.rate hh fill g pad A k S b := by
  rw [rate_eq]
  simp_rw [missed_eq hh fill g pad A k S v room go]
  unfold mean
  rw [Finset.sum_add_distrib, add_div]
  exact congrArg (· + _) (mean_const pos _)

theorem residual_eq (pos : 0 < u) :
    residual J k hh K e f S (select A) =
      Residual.gap (clear q k) hh K e f S (select A) k +
      diff (V.rate hh fill g pad A k S) := by
  change mean (fun s ↦ diff (Residual.missed (screen (J s) k) hh K e f S (select A) k)) =
    diff (Residual.missed (clear q k) hh K e f S (select A) k) + _
  rw [mean_diff]
  simp only [diff]
  rw [V.mean_eq hh fill g pad A k S v room go pos, V.mean_eq hh fill g pad A k S v room go pos]
  ring

end Program
end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile
