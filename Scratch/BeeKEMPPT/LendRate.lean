module

public import Scratch.BeeKEMPPT.LendBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Levels

variable {P : Suite} {n m q h : Nat}
variable (F : Mask m q) (M : Profile m q) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (fill : P.SK) (k : Nat) (A : Family P n m q)
    (pad : Bits n) (i j : Wide.Slot q) (b : Bool) (enc : P.DK → Bits n)

theorem funds_world (sub : Neighborhood.Sub M.leaves F)
    (K : Keys P) (x : Wide.Sample P n m q h) :
    funds F hh fill (Levels.world M K j x) = funds F hh fill x.1.1.2.1.1 := by
  funext a
  unfold funds restrict
  split
  · rfl
  rename_i off
  have keep : M.mark (Copies.location hh a) = false := by
    apply Bool.eq_false_iff.mpr
    intro mark
    apply off
    apply sub.atCoord
    have on := Levels.leaves_cover M mark
    cases a <;> exact on
  rw [Copies.bank_location,Copies.bank_location,Levels.name_keep M K j x keep]

theorem flex_run (sub : Neighborhood.Sub M.leaves F)
    (K : Keys P) (w : FlexTrial P n m q h) (s c : Nat)
    (range : j.val ≤ s ∧ s ≤ j.val+1)
    (now : c = if j.val < s then min h (M.keep j) else 0) :
    (flexCell F M test hh fill k A pad i j b enc).run c ((rowSource M j).load w) =
      full F M test hh (derived enc) fill k A pad i b s
        (refreshFlex enc (Levels.scene M K j) j w) := by
  have eq : funds F hh fill (refreshFlex enc (Levels.scene M K j) j w).1.1.1 =
      funds F hh fill w.1.1.1.2.1.1.1 :=
    funds_world F M hh fill j sub K (stripFlex w)
  rw [full,eq]
  exact Levels.flex_run M test hh fill k (A _) pad i j b enc K w s c range now

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

noncomputable def flexDelta : ℝ :=
  let J := rowSource (P := P) (n := n) (h := h) M j
  let D := flexCell F M test hh fill k A pad i j b enc
  let μ := Flex.tapes (Plain.supply S n m q h) n h (count m q h)
  (∑ l, diff (Batch.hkr μ (J.hk l (D.nike l)))) +
  (∑ l, diff (Batch.cpa μ (J.se l (D.se l))))

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
variable {S} {K : Keys P} (v : Two.Consistent S K)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (sub : Neighborhood.Sub M.leaves F)

include v independent uniformKey sub

theorem flex_prob (s c : Nat) (range : j.val ≤ s ∧ s ≤ j.val+1)
    (now : c = if j.val < s then min h (M.keep j) else 0) :
    prob F M test hh (derived enc) fill k A pad i b S s =
      (rowSource M j).flexProb (flexCell F M test hh fill k A pad i j b enc)
        (Plain.supply S n m q h) c := by
  let E := {w | full F M test hh (derived enc) fill k A pad i b s w = true}
  have law := refreshFlex_preserving S j uniformKey
    (Levels.scene_preserving M S v independent n h j)
  have pre : {w | (flexCell F M test hh fill k A pad i j b enc).run c ((rowSource M j).load w)
      = true} = refreshFlex enc (Levels.scene M K j) j ⁻¹' E := by
    ext w
    exact iff_of_eq (congrArg (· = true)
      (flex_run F M test hh fill k A pad i j b enc sub K w s c range now))
  rw [Boundary.Source.flexProb,pre]
  exact (law.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).symm

theorem flex_signed :
    prob F M test hh (derived enc) fill k A pad i b S j.val -
        prob F M test hh (derived enc) fill k A pad i b S (j.val+1) =
      flexDelta F M test hh fill k A pad i j b enc S := by
  have each := flex_prob F M test hh fill k A pad i j b enc v independent uniformKey sub
  rw [each j.val 0 (by omega) (by simp),
    each (j.val+1) (min h (M.keep j)) (by omega) (by simp)]
  exact (rowSource M j).flex_signed (flexCell F M test hh fill k A pad i j b enc)
    (Plain.supply S n m q h) independent

theorem flex_telescope (s : Nat) (le : s ≤ q+1) :
    prob F M test hh (derived enc) fill k A pad i b S 0 -
        prob F M test hh (derived enc) fill k A pad i b S s =
      ∑ a : Fin s, flexDelta F M test hh fill k A pad i (Fin.castLE le a) b enc S := by
  rw [← Finset.sum_range_sub' (prob F M test hh (derived enc) fill k A pad i b S) s,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun a _ ↦
    flex_signed F M test hh fill k A pad i (Fin.castLE le a) b enc v independent uniformKey sub

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend
