module

public import Proofs.BeeKEM.Security.SelectLevelsRaw
public import Proofs.BeeKEM.Security.SelectLevelsTarget
public import Proofs.BeeKEM.Security.PlainStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Phase.Private.Single
variable {L : Nat}
variable (M : Profile m q) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat)
    (A : Player P n m) (pad : Bits n) (i j : Slot q) (b : Bool)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

noncomputable def rawDelta : ℝ :=
  let J := rowSource (P := P) (n := n) (h := h) M j
  let D := rawCell M test hh e fill k A pad i j b
  let R := Plain.supply S n m q h
  let μ := Raw.tapes R n h (count m q h)
  (∑ l, diff (Batch.hkr μ (J.hk l (D.nike l)))) +
  (∑ l, diff (Batch.cpa μ (J.se l (D.se l)))) +
  (∑ l, diff (J.outRate D R l))

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
variable {S} {K : Keys P} (v : Two.Consistent S K)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

include v independent

theorem raw_prob (s c : Nat) (range : j.val ≤ s ∧ s ≤ j.val+1)
    (now : c = if j.val < s then min h (M.keep j) else 0) :
    prob M test hh (plain e) fill k (fun _ ↦ A) pad i b S s =
      (rowSource M j).rawProb (rawCell M test hh e fill k A pad i j b)
        (Plain.supply S n m q h) c := by
  let E := {w | full M test hh (plain e) fill k (fun _ ↦ A) pad i b s w = true}
  have law := refreshRaw_preserving S j (scene_preserving M S v independent n h j)
  have pre : {w | (rawCell M test hh e fill k A pad i j b).run c ((rowSource M j).load w)
      = true} = refreshRaw (scene M K j) j ⁻¹' E := by
    ext w
    exact iff_of_eq (congrArg (· = true)
      (raw_run M test hh e fill k A pad i j b K w s c range now))
  rw [Boundary.Source.rawProb, pre]
  exact (law.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).symm

theorem raw_step :
    let p := prob M test hh (plain e) fill k (fun _ ↦ A) pad i b S
    let D := rawCell M test hh e fill k A pad i j b
    let u := (rowSource M j).rawProb D (Plain.supply S n m q h)
    p j.val = u 0 ∧ p (j.val+1) = u (min h (M.keep j)) := by
  have each := raw_prob M test hh e fill k A pad i j b v independent
  exact ⟨each _ _ (by omega) (by simp), each _ _ (by omega) (by simp)⟩

theorem raw_signed :
    prob M test hh (plain e) fill k (fun _ ↦ A) pad i b S j.val -
        prob M test hh (plain e) fill k (fun _ ↦ A) pad i b S (j.val+1) =
      rawDelta M test hh e fill k A pad i j b S := by
  obtain ⟨lo, hi⟩ := raw_step M test hh e fill k A pad i j b v independent
  rw [lo, hi]
  exact (rowSource M j).raw_signed (rawCell M test hh e fill k A pad i j b)
    (Plain.supply S n m q h) independent (aligned M test hh e fill k A pad i j b)

theorem raw_telescope (s : Nat) (le : s ≤ q+1) :
    prob M test hh (plain e) fill k (fun _ ↦ A) pad i b S 0 -
        prob M test hh (plain e) fill k (fun _ ↦ A) pad i b S s =
      ∑ a : Fin s, rawDelta M test hh e fill k A pad i (Fin.castLE le a) b S := by
  rw [← Finset.sum_range_sub' (prob M test hh (plain e) fill k (fun _ ↦ A) pad i b S) s,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun a _ ↦
    raw_signed M test hh e fill k A pad i (Fin.castLE le a) b v independent

theorem raw_pair (deep : h ≤ M.keep i) (limit : Game.QueryBound A (q+1)) :
    diff (fun b ↦ prob M test hh (plain e) fill k (fun _ ↦ A) pad i b S 0) =
      ∑ a : Fin (i.val+1), diff (fun b ↦
        rawDelta M test hh e fill k A pad i (Fin.castLE i.isLt a) b S) := by
  have tel := fun b ↦ raw_telescope M test hh e fill k A pad i b v independent (i.val+1) i.isLt
  simp only [diff, Finset.sum_sub_distrib, ← tel]
  rw [last M test hh (plain e) fill k (fun _ ↦ A) pad i (i.val+1) S (by omega) deep
    (fun _ ↦ limit)]
  ring

variable (G : Groups m q L)

noncomputable def Groups.rawSum (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat)
    (A : Player P n m) (pad : Bits n) (i : Slot q) (S : Sources P Unit) : ℝ :=
  ∑ r, ∑ a : Fin (i.val+1), diff (fun b ↦
    rawDelta (G.profile r) (judge G.part k i r) hh e fill k A pad i (Fin.castLE i.isLt a) b S)

variable {hh e k A}

theorem raw_target (d : Target.Choice m q) (limit : Game.QueryBound A (q+1))
    (room : Nat.clog 2 (q+2) < h) (before : Target.Before d A)
    (cover : G.Covers hh K e Data.unchanged k (fun _ ↦ A) d.2.2.1 S) :
    diff (Plain.rate (q := q) hh K e S A k) =
      G.rawSum hh e fill k A pad d.2.2.1 S := by
  let D := generate m q h hh K e
  have eq := target_sum D Data.unchanged (fun _ ↦ A) k (draws S m q h) G.part
    (fun _ ↦ limit) (fun _ ↦ before)
  dsimp only [Data.derivedEvent] at eq
  rw [Data.original] at eq
  refine eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [show slice D Data.unchanged (fun _ ↦ A) k (draws S m q h) G.part d.2.2.1 r = _
    from funext (slice_eq (fun _ ↦ limit) room (plain e) fill pad v (plain_matches e) cover r)]
  exact raw_pair _ _ hh e fill k A pad _ v independent (cover.1 r) limit

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
