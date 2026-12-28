module

public import Proofs.BeeKEM.Security.PhaseAutoPlan
public import Proofs.BeeKEM.Security.PhaseBalance

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)

variable {X : Type} {P : Suite} {n m q h k L M N : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable (C : X → Common.Menu m q L) (k : Nat) {hh : 0 < h} {K : Keys P}
    {S : Sources P Unit} {e : P.SK ↪ Bits n} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

local notation "G" => generate m q h hh K e

include v in
theorem audit_bounds (mark : Starts P m q) (B : Observers P n m q X)
    (A : Derived.Tagged P n m q) (g : MapKey P n) (f : Transform (Draw P m q h) n)
    (matchKey : Wide.Select.Matches g e f) {a d c : ℝ}
    (primary : a = Route.gap
      (route (plan C (all m) k) (trees k mark B A hh fill g))
      (rules C k) S A hh K e f + d)
    (secondary : diff (Census.hit
      (route (plan C (all m) k) (trees k mark B A hh fill g))
      (rules C k) (Mass.any m) G f A S) = c) :
    Bounds a d c (error C k mark B G f A S) (expected C k mark B G f A S) := by
  let R := route (plan C (all m) k) (trees k mark B A hh fill g)
  have both := directional R (rules C k) (Mass.any m) G f A S Mass.admits_any
  rw [expected_eq C k mark B f A S hh fill g matchKey v] at both
  rw [primary, ← secondary]
  refine ⟨?_,?_,?_⟩
  · rw [add_sub_cancel_right]
    exact (Route.gap_le R (rules C k) f A S hh K e).trans_eq
      (risk_eq C (all m) k mark B f A hh fill g S matchKey v)
  · rw [add_comm _ d, ← sub_sub, sub_self, zero_sub]
    exact both.1
  · rw [add_sub_cancel_right]
    exact both.2

variable [Countable X]
include v room independent

theorem raw_bounds (mark : User m → Bool) (B : Observer P n m X) {A : Wide.Player P n m}
    (limit : Game.QueryBound A (q+1)) :
    let cost := fun b ↦ 2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h *
      rawDelta (Plain.supply S n m q h) (raw C k mark B hh e fill pad A b)
    Bounds (diff (Plain.rate (q := q) hh K e S A k)) (cost false) (cost true)
      (error C k (fun _ ↦ mark) (fun _ ↦ B) G Data.unchanged (fun _ ↦ A) S)
      (expected C k (fun _ ↦ mark) (fun _ ↦ B) G Data.unchanged (fun _ ↦ A) S) := by
  let J := plan C (all m) k
  let T := (decideTree (q := q) mark hh fill (plain e) k (opening mark B A)).remember
  have ok := audit C k (fun _ ↦ A) S (route J (fun _ ↦ T))
  apply audit_bounds C k fill v _ _ _ (plain e) _ (plain_matches e)
  · exact Route.original fill pad v room (by decide) (one_mul L).symm independent
      (stable J (fun _ ↦ T)) limit ok.reads (raw_match J K T)
  · exact Census.original fill pad v room (by decide) (one_mul L).symm independent
      (stable J (fun _ ↦ T)) limit ok (raw_match J K T)

theorem flex_bounds (mark : Starts P m q) (B : Observers P n m q X)
    {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) :
    let cost := fun b ↦ 2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h *
      flexDelta (Plain.supply S n m q h) (flex C k mark B hh enc fill pad A b)
    Bounds (diff (Derived.rate hh K e enc decode S A k)) (cost false) (cost true)
      (error C k mark B G (Derived.transform enc decode) A S)
      (expected C k mark B G (Derived.transform enc decode) A S) := by
  let J := plan C (all m) k
  let T := trees k mark B A hh fill (derived enc)
  have ok := audit C k A S (route J T)
  apply audit_bounds C k fill v _ _ _ (derived enc) _ (derived_matches enc parse)
  · exact Route.exported fill pad v room (by decide) (one_mul L).symm independent
      (stable J T) parse uniformKey limit ok.reads (flex_match J T K)
  · exact Census.exported fill pad v room (by decide) (one_mul L).symm independent
      (stable J T) parse uniformKey limit ok (flex_match J T K)

end Proofs.BeeKEM.Security.Live.Phase.Auto
