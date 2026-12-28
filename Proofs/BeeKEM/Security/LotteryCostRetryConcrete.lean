module

public import Proofs.BeeKEM.Security.LotteryCostRetryOriginal
public import Proofs.BeeKEM.Security.ConcreteRetry

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k w a r : Nat}

section Arbitrary

variable {Ω : Type} [MeasurableSpace Ω] (C : Menu m q w) (k : Nat)
    (D : Data (User m) Ω P n) (f : Transform Ω n) (B : Ω → Player P n m)
    (μ : Measure Ω)

theorem lowProb_zero (ok : Abundant C k D f B μ a) (b : Bool) :
    lowProb C k D f B μ a b = 0 := by
  have fst : MeasurePreserving Prod.fst (law μ (uniform n)) μ := measurePreserving_fst
  unfold lowProb
  rw [measureReal_def, show law μ (uniform n)
      {x | sparseEvent C k (visible k D f B b x) a} = 0 from ?_, ENNReal.toReal_zero]
  apply measure_eq_zero_iff_ae_notMem.mpr
  refine (fst.quasiMeasurePreserving.ae (ok b)).mono fun x hx bad ↦ ?_
  exact bad.2 (fun i sc ↦ hx x.2 sc.1 bad.1 i sc)

theorem margin_zero (ok : Abundant C k D f B μ a) : margin C k D f B μ a = 0 := by
  simp only [margin, lowProb_zero C k D f B μ ok, max_self]

end Arbitrary

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {hh : 0 < h} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    {ε : ℝ≥0∞}
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)

variable (C : Menu m q w) (pos : 0 < a) (rep : 0 < r)

include v room in
theorem lowProb_eq {σ : Type} {f : Transform (Draw P m q h) n} (g : MapKey P n)
    (go : Matches g e f) (A : Meter.Actor.Tagged P m n q σ) (b : Bool) :
    lowProb C k (generate m q h hh K e) f (fun x ↦ Meter.Actor.select A (Derived.tags x))
      (draws S m q h) a b = low hh fill g pad A k b S C a :=
  (Audit.Honest.record_law hh fill g pad A k S v room go (fun _ ↦ b)
    (fun tr ↦ sparseEvent C k tr a)).symm

include v room independent fixed

theorem raw_guarantee {A : Player P n m} (limit : Game.QueryBound A (q+1)) :
    let J := table C (Nat.mul_pos pos rep)
    let D := grouped (rawSet J k hh e fill A pad)
    let R := Plain.supply S n m q h
    let risk := margin C k (generate m q h hh K e) Data.unchanged (fun _ ↦ A) (draws S m q h) a
    OriginalResult q hh K e S A k
      (|Residual.gap (q := q) (clear q k) hh K e Data.unchanged S (fun _ ↦ A) k| + (risk + delta q r) +
      2 * (((q+1)*(a*r) : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D R) ε :=
  raw_approx fill pad v room independent fixed _ (total C (a*r)) limit
    (compare_rare C k _ _ _ _ pos rep)

theorem flex_guarantee {A : Derived.Tagged P n m q} {decode : Bits n → P.SK}
    {enc : P.DK → Bits n} (parse : Function.LeftInverse decode e)
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (uniformKey : MeasurePreserving enc S.keys (uniform n)) :
    let J := table C (Nat.mul_pos pos rep)
    let D := grouped (flexSet J k hh enc fill A pad)
    let R := Plain.supply S n m q h
    let risk := margin C k (generate m q h hh K e) (Derived.transform enc decode)
      (fun x ↦ A (Derived.tags x)) (draws S m q h) a
    DerivedResult hh K e enc decode S A k
      (|Residual.gap (q := q) (clear q k) hh K e (Derived.transform enc decode) S A k| +
      (risk + delta q r) + 2 * (((q+1)*(a*r) : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
      Flex.oneBound D R) ε :=
  flex_approx fill pad v room independent fixed _ (total C (a*r)) parse limit uniformKey
    (compare_rare C k _ _ _ _ pos rep)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile
