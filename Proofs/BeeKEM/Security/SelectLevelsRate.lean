module

public import Proofs.BeeKEM.Security.SelectLevelsEngine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (M : Profile m q) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (i j : Slot q) (b : Bool)
    (enc : P.DK → Bits n)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

noncomputable def flexDelta : ℝ :=
  let J := rowSource (P := P) (n := n) (h := h) M j
  let D := flexCell M test hh fill k A pad i j b enc
  let μ := Flex.tapes (Plain.supply S n m q h) n h (count m q h)
  (∑ l, diff (Batch.hkr μ (J.hk l (D.nike l)))) +
  (∑ l, diff (Batch.cpa μ (J.se l (D.se l))))

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
variable {S} {K : Keys P} (v : Two.Consistent S K)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))

include v independent uniformKey

theorem flex_prob (s c : Nat) (range : j.val ≤ s ∧ s ≤ j.val+1)
    (now : c = if j.val < s then min h (M.keep j) else 0) :
    prob M test hh (derived enc) fill k A pad i b S s =
      (rowSource M j).flexProb (flexCell M test hh fill k A pad i j b enc)
        (Plain.supply S n m q h) c := by
  let E := {w | full M test hh (derived enc) fill k A pad i b s w = true}
  have law := refreshFlex_preserving S j uniformKey (scene_preserving M S v independent n h j)
  have pre : {w | (flexCell M test hh fill k A pad i j b enc).run c ((rowSource M j).load w)
      = true} = refreshFlex enc (scene M K j) j ⁻¹' E := by
    ext w
    exact iff_of_eq (congrArg (· = true)
      (flex_run M test hh fill k A pad i j b enc K w s c range now))
  rw [Boundary.Source.flexProb, pre]
  exact (law.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).symm

theorem flex_step :
    let p := prob M test hh (derived enc) fill k A pad i b S
    let D := flexCell M test hh fill k A pad i j b enc
    let u := (rowSource M j).flexProb D (Plain.supply S n m q h)
    p j.val = u 0 ∧ p (j.val+1) = u (min h (M.keep j)) := by
  have each := flex_prob M test hh fill k A pad i j b enc v independent uniformKey
  exact ⟨each _ _ (by omega) (by simp), each _ _ (by omega) (by simp)⟩

theorem flex_signed :
    prob M test hh (derived enc) fill k A pad i b S j.val -
        prob M test hh (derived enc) fill k A pad i b S (j.val+1) =
      flexDelta M test hh fill k A pad i j b enc S := by
  obtain ⟨lo, hi⟩ := flex_step M test hh fill k A pad i j b enc v independent uniformKey
  rw [lo, hi]
  exact (rowSource M j).flex_signed (flexCell M test hh fill k A pad i j b enc)
    (Plain.supply S n m q h) independent

theorem flex_telescope (s : Nat) (le : s ≤ q+1) :
    prob M test hh (derived enc) fill k A pad i b S 0 -
        prob M test hh (derived enc) fill k A pad i b S s =
      ∑ a : Fin s, flexDelta M test hh fill k A pad i (Fin.castLE le a) b enc S := by
  rw [← Finset.sum_range_sub' (prob M test hh (derived enc) fill k A pad i b S) s,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun a _ ↦
    flex_signed M test hh fill k A pad i (Fin.castLE le a) b enc v independent uniformKey

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
