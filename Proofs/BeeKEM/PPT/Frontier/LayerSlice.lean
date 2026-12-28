module

public import Proofs.BeeKEM.Security.SelectLevelsRemainder
public import Proofs.BeeKEM.Security.SelectLevelsOmitted

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Groups

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {P : Suite} {n m q h L : Nat}
    (G : Slot q → Groups m q L) {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} {k : Nat} {A : Derived.Tagged P n m q}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {S : Sources P Unit} (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h) (g : MapKey P n) (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K)

include limit room v in
theorem all_missing (go : Matches g e f) :
    let D := generate m q h hh K e
    diff (fun b ↦ (law (draws S m q h) (uniform n)).real
      (D.derivedEvent f (fun x ↦ A (Derived.tags x)) k b)) =
      (∑ i, ∑ r, diff (fun b ↦ prob ((G i).profile r) (judge (G i).part k i r)
        hh g fill k A pad i b S 0)) + ∑ i, diff ((G i).missedRate hh K e f k A i S) := by
  intro D
  rw [Screen.sum D f (fun x ↦ A (Derived.tags x)) k (draws S m q h) (fun _ ↦ limit _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diff, slice_sum D f _ k _ (G i).part i true, slice_sum D f _ k _ (G i).part i false]
  simp only [diff, missed_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [(G i).slice_missing limit room g fill pad v go r true,
    (G i).slice_missing limit room g fill pad v go r false, add_sub_add_comm]

variable (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (deep : ∀ i r, h ≤ ((G i).profile r).keep i)

include limit room v independent deep in
theorem flex_all_missing (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n)) :
    diff (Derived.rate hh K e enc decode S A k) =
      (∑ i, (G i).flexSum hh fill k A pad i enc S) +
        ∑ i, diff ((G i).missedRate hh K e (Derived.transform enc decode) k A i S) := by
  refine (all_missing G limit room (derived enc) fill pad v
    (derived_matches enc parse)).trans (congrArg (· + _) ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Finset.sum_congr rfl fun r _ ↦
    flex_pair _ _ hh fill k A pad i S enc v independent uniformKey (deep i r) limit

include room v independent deep in
theorem raw_all_missing {B : Player P n m} (bound : Game.QueryBound B (q+1)) :
    diff (Plain.rate (q := q) hh K e S B k) =
      (∑ i, (G i).rawSum hh e fill k B pad i S) +
        ∑ i, diff ((G i).missedRate hh K e Data.unchanged k (fun _ ↦ B) i S) := by
  have eq := all_missing G (k := k) (hh := hh) (A := fun _ ↦ B)
    (fun _ ↦ bound) room (plain e) fill pad v (plain_matches e)
  dsimp only [Data.derivedEvent] at eq
  rw [Data.original] at eq
  refine eq.trans (congrArg (· + _) ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Finset.sum_congr rfl fun r _ ↦
    raw_pair _ _ hh e fill k B pad i v independent (deep i r) bound

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Groups
