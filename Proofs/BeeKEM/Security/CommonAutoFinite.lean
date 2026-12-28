module

public import Proofs.BeeKEM.Security.CommonAutoCheck
public import Proofs.BeeKEM.Security.CommonPrefixFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open AllowedTargets

theorem read_all (A : Player P n m) : Public.Reads (fun a c ↦ all m a c = true) A := by
  simp only [all, eq_self]
  exact Public.Reads.all _

theorem enlarge {U Ω V R : Type} [MeasurableSpace Ω]
    {game : Game U Ω V R} {μ : Measure Ω} {A : Game.Player U R}
    {bad : (Nat → Bool) → Set Ω} {d d' : ℝ} {ε : ℝ≥0∞}
    (h : game.Guarantee μ A k bad d ε) (le : d ≤ d') :
    game.Guarantee μ A k bad d' ε :=
  ⟨h.confidentiality.trans le, h.reliability, h.score.trans
    (add_le_add (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal le) _) le_rfl)⟩

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (C : X → Menu m q L) (k : Nat)

noncomputable def error (mark : Starts P m q) (B : Observers P n m q X)
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q) (S : Sources P Unit) :=
  (draws S m q h).real {x | ¬ covered C (all m) k mark B D f A x}

theorem error_zero (mark : Starts P m q) (B : Observers P n m q X)
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q) (S : Sources P Unit) :
    error C k mark B D f A S = 0 ↔ Checked C (all m) k mark B D f A S := by
  rw [error, measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem, Checked]
  simp only [Set.mem_ofPred_eq, not_not]

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
variable [Countable X]
variable {hh : 0 < h} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    {ε : ℝ≥0∞}
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)

include v room independent fixed

theorem raw_bound (mark : User m → Bool) (B : Observer P n m X) {A : Player P n m}
    (limit : Game.QueryBound A (q+1)) :
    let J := plan C (all m) k
    let T := (decideTree (q := q) mark hh fill (plain e) k (opening mark B A)).remember
    let D := combine (rawSet (extend J) (original J T) hh e fill A pad)
    let S' := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (error C k (fun _ ↦ mark) (fun _ ↦ B) (generate m q h hh K e) Data.unchanged
        (fun _ ↦ A) S +
        2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D S') ε := by
  have result := Adaptive.raw_guarantee (hh := hh) (e := e) fill pad v room
    (by decide) (one_mul L).symm independent fixed limit
    (supports C (all m) k (fun _ ↦ mark) (fun _ ↦ opening mark B A)
      (fun _ ↦ A) hh fill (plain e) S (fun _ ↦ read_all _))
  refine enlarge result (add_le_add ?_ le_rfl)
  exact (gap_le _ _ _ _ S hh K e).trans_eq
    (risk_eq C (all m) k (fun _ ↦ mark) (fun _ ↦ B) Data.unchanged (fun _ ↦ A)
      hh fill (plain e) S (plain_matches e) v)

theorem flex_bound (mark : Starts P m q) (B : Observers P n m q X)
    {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) :
    let J := plan C (all m) k
    let T := trees k mark B A hh fill (derived enc)
    let D := combine (flexSet (extend J) (exported J T) hh enc fill A pad)
    let S' := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (error C k mark B (generate m q h hh K e) (Derived.transform enc decode) A S +
        2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D S') ε := by
  have result := Adaptive.flex_guarantee (hh := hh) fill pad v room
    (by decide) (one_mul L).symm independent fixed parse uniformKey limit
    (supports C (all m) k mark (fun t ↦ opening (mark t) (B t) (A t))
      A hh fill (derived enc) S (fun _ ↦ read_all _))
  refine enlarge result (add_le_add ?_ le_rfl)
  exact (gap_le _ _ _ _ S hh K e).trans_eq
    (risk_eq C (all m) k mark B (Derived.transform enc decode) A
      hh fill (derived enc) S (derived_matches enc parse) v)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto
