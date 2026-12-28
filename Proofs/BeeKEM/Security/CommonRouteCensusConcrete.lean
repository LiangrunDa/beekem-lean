module

public import Proofs.BeeKEM.Security.CommonRouteCensusFinite
public import Proofs.BeeKEM.Security.CommonAutoFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open AllowedTargets

variable {J : X → Design m q k L M} {p : Residual.Rule m} [Countable X]
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {R : Branch P m q h X} {hh : 0 < h} {B : Nat} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (positive : 0 < M) (size : L = M * B)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (stable : Uniform R J)

variable {ε : ℝ≥0∞}
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)

include fixed v room positive size independent stable

section Original
variable {A : Player P n m} {pick : Fin L → RawPick P m q h X}
    (limit : Game.QueryBound A (q+1)) (audit : Audit R J p S (fun _ ↦ A))
    (choose : ∀ r, RawMatch R (branch J r) K (pick r))

include limit audit choose

theorem raw_guarantee :
    let D := combine (Route.rawSet J pick hh e fill A pad)
    let T := combine (rawSet J p pick hh e fill A pad)
    let S' := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (penalty R J p (generate m q h hh K e) Data.unchanged (fun _ ↦ A) S +
        2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * (Raw.oneBound D S' + Raw.oneBound T S')) ε := by
  intro D T S'
  have bound := Route.raw_guarantee (hh := hh) (e := e) fill pad v room positive size independent
    stable fixed limit audit.reads choose
  refine Adaptive.Prefix.Auto.enlarge bound ?_
  rw [mul_add _ (Raw.oneBound D S') (Raw.oneBound T S'), add_comm (_ * Raw.oneBound D S') (_ * Raw.oneBound T S'), ← add_assoc]
  refine add_le_add ?_ le_rfl
  refine (transfer R J p _ _ _ S audit.permits).trans (add_le_add le_rfl ?_)
  rw [original fill pad v room positive size independent stable limit audit choose,
    Raw.oneBound_eq T S' v.pair, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

end Original

section DerivedOutput
variable {A : Derived.Tagged P n m q} {pick : Fin L → FlexPick P m q h X}
    {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (audit : Audit R J p S A)
    (choose : ∀ r, FlexMatch R (branch J r) K (pick r))

include parse uniformKey limit audit choose

theorem flex_guarantee :
    let D := combine (Route.flexSet J pick hh enc fill A pad)
    let T := combine (flexSet J p pick hh enc fill A pad)
    let S' := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (penalty R J p (generate m q h hh K e) (Derived.transform enc decode) A S +
        2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * (Flex.oneBound D S' + Flex.oneBound T S')) ε := by
  intro D T S'
  have bound := Route.flex_guarantee (hh := hh) (e := e) fill pad v room positive size independent
    stable fixed parse uniformKey limit audit.reads choose
  refine Adaptive.Prefix.Auto.enlarge bound ?_
  rw [mul_add _ (Flex.oneBound D S') (Flex.oneBound T S'), add_comm (_ * Flex.oneBound D S') (_ * Flex.oneBound T S'), ← add_assoc]
  refine add_le_add ?_ le_rfl
  refine (transfer R J p _ _ _ S audit.permits).trans (add_le_add le_rfl ?_)
  rw [exported fill pad v room positive size independent stable parse uniformKey limit audit choose,
    Flex.oneBound_eq T S' v.pair, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact abs_add_le _ _

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census
