module

public import Proofs.BeeKEM.Security.SelectLevelsMissing

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Phase.Private.Single

namespace Groups

variable {L : Nat} (G : Groups m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (S : Sources P Unit)

variable {hh K e f k A i S} (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h) (g : MapKey P n) (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K)

include limit room v in
theorem slice_missing (go : Matches g e f) (r : Fin L) (b : Bool) :
    let D := generate m q h hh K e
    slice D f (fun x ↦ A (Derived.tags x)) k (draws S m q h) G.part i r b =
      prob (G.profile r) (judge G.part k i r) hh g fill k A pad i b S 0 +
      (law (draws S m q h) (uniform n)).real (G.missing hh K e f k A i r b) := by
  intro D
  have eq :
      (law (draws S m q h) (uniform n)).real (G.retained hh K e f k A i r b) =
        prob (G.profile r) (judge G.part k i r) hh g fill k A pad i b S 0 := by
    simpa only [judge_iff, retained] using
      watched_first (G.profile r) hh k A limit room (judge G.part k i r) g fill pad i S go v b
  rw [← eq, missing, measureReal_sdiff (G.retained_subset hh K e f k A i r b)
    (G.retained_measurable hh K e f k A i r b), add_sub_cancel]
  rfl

variable (d : Target.Choice m q) (before : ∀ tags, Target.Before d (A tags))

include limit room v before in
theorem target_missing (go : Matches g e f) :
    let D := generate m q h hh K e
    diff (fun b ↦ (law (draws S m q h) (uniform n)).real
      (D.derivedEvent f (fun x ↦ A (Derived.tags x)) k b)) =
      (∑ r, diff (fun b ↦ prob (G.profile r) (judge G.part k d.2.2.1 r)
        hh g fill k A pad d.2.2.1 b S 0)) + diff (G.missedRate hh K e f k A d.2.2.1 S) := by
  intro D
  rw [target_sum D f (fun x ↦ A (Derived.tags x)) k (draws S m q h) G.part
    (fun _ ↦ limit _) (fun _ ↦ before _)]
  simp only [diff, missed_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [G.slice_missing limit room g fill pad v go r true,
    G.slice_missing limit room g fill pad v go r false]
  ring

variable (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (deep : ∀ r, h ≤ (G.profile r).keep d.2.2.1)

include limit room v before independent deep in
theorem flex_missing (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n)) :
    diff (Derived.rate hh K e enc decode S A k) =
      G.flexSum hh fill k A pad d.2.2.1 enc S +
      diff (G.missedRate hh K e (Derived.transform enc decode) k A d.2.2.1 S) := by
  refine (G.target_missing limit room (derived enc) fill pad v d before
    (derived_matches enc parse)).trans (congrArg (· + _) ?_)
  exact Finset.sum_congr rfl fun r _ ↦
    flex_pair _ _ hh fill k A pad _ S enc v independent uniformKey (deep r) limit

include room v independent deep in
theorem raw_missing {B : Player P n m} (bound : Game.QueryBound B (q+1))
    (single : Target.Before d B) :
    diff (Plain.rate (q := q) hh K e S B k) =
      G.rawSum hh e fill k B pad d.2.2.1 S +
      diff (G.missedRate hh K e Data.unchanged k (fun _ ↦ B) d.2.2.1 S) := by
  have eq := G.target_missing (k := k) (hh := hh) (A := fun _ ↦ B)
    (fun _ ↦ bound) room (plain e) fill pad v d (fun _ ↦ single) (plain_matches e)
  dsimp only [Data.derivedEvent] at eq
  rw [Data.original] at eq
  refine eq.trans (congrArg (· + _) ?_)
  exact Finset.sum_congr rfl fun r _ ↦
    raw_pair _ _ hh e fill k B pad _ v independent (deep r) bound

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
