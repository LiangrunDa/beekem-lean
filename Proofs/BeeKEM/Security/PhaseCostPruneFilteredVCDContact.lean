module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPanelWindow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

open Neighborhood (Coord)
open scoped ENNReal

variable {m q n : Nat} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → Trace m) (H : Coord m q → Bool) (k : Nat)

def equal (b : Bool) (x y : Trace m) : Bool :=
  (Pack.Labeling.coords m q).all fun c ↦ !H c ||
    (side (observation m q) k b x c == side (observation m q) k b y c)

def hit (x y : Trace m) : Bool := equal H k false x y || equal H k true x y

def outside (x y : Trace m) : Bool :=
  (Pack.Labeling.coords m q).any fun c ↦ !H c && clash (observation m q) k x y c

theorem equal_iff (b : Bool) (x y : Trace m) :
    equal H k b x y = true ↔ ∀ c, H c = true →
      side (observation m q) k b x c = side (observation m q) k b y c := by
  simp only [equal,List.all_eq_true,Pack.Labeling.mem_coords,true_implies,
    Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq]
  apply forall_congr'
  intro c
  cases H c <;> simp

theorem outside_iff (x y : Trace m) :
    outside H k x y = true ↔
      ∃ c, H c = false ∧ clash (observation m q) k x y c = true := by
  simp only [outside,List.any_eq_true,Pack.Labeling.mem_coords,true_and,Bool.and_eq_true,
    Bool.not_eq_true']

noncomputable def degree (x : Trace m) : ℝ := μ.real {u | hit H k x (X u) = true}

def avoid (x : Trace m) (B : Nat) : Prop :=
  possible q k x = false ∨ (B:ℝ) * degree μ X H k x < 1

noncomputable def single (B : Nat) := μ.real {u | avoid μ X H k (X u) B}

noncomputable def pair := (μ.prod μ).real {p | outside H k (X p.1) (X p.2) = true}

noncomputable def penalty (B : Nat) := single μ X H k B + pair μ X H k

theorem nonnegative (B : Nat) : 0 ≤ penalty μ X H k B :=
  add_nonneg measureReal_nonneg measureReal_nonneg

variable [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ]
    {B : Nat} {s : Finset (Fin n)} {Y : Fin n → Trace m}

theorem disjoint (b : Bool)
    (active : ∀ c, relevant (observation m q) k (Set.range Y) c → H c = true)
    (inj : Set.InjOn (ends q k Y b) s) :
    (∑ i ∈ s, μ.real {u | equal H k b (Y i) (X u) = true}) ≤ 1 := by
  let E := fun i ↦ {u | equal H k b (Y i) (X u) = true}
  have ok : Set.PairwiseDisjoint (↑s) E := by
    intro i hi j hj ne
    apply Set.disjoint_left.mpr
    intro u hu hv
    apply ne
    apply inj hi hj
    apply agree.mpr
    intro c hc
    exact ((equal_iff H k _ _ _).mp hu c (active c hc)).trans
      ((equal_iff H k _ _ _).mp hv c (active c hc)).symm
  refine (sum_measureReal_le_measureReal_univ (μ := μ)
    (fun i _ ↦ (Set.to_countable (E i)).measurableSet) ok).trans ?_
  simp [measureReal_def]

theorem mass_bound
    (active : ∀ c, relevant (observation m q) k (Set.range Y) c → H c = true)
    (inj : ∀ b, Set.InjOn (ends q k Y b) s) :
    (∑ i ∈ s, degree μ X H k (Y i)) ≤ 2 := by
  let E := fun b i ↦ {u | equal H k b (Y i) (X u) = true}
  have one (i) : degree μ X H k (Y i) ≤ μ.real (E false i) + μ.real (E true i) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le (E false i) (E true i))
    exact fun _ hu ↦ (Bool.or_eq_true ..).mp hu
  refine (Finset.sum_le_sum (fun i _ ↦ one i)).trans ?_
  rw [Finset.sum_add_distrib]
  exact (add_le_add (disjoint μ X H k false active (inj false))
    (disjoint μ X H k true active (inj true))).trans_eq (by norm_num)

theorem width_bound
    (valid : ∀ i, ¬avoid μ X H k (Y i) B)
    (inside : ∀ i j, i ≠ j → outside H k (Y i) (Y j) = false) :
    width q k Y ≤ B+B := by
  have ok : Clear q k (Set.range Y) := by
    rintro x ⟨i,rfl⟩
    exact Bool.eq_true_of_not_eq_false (fun no ↦ valid i (Or.inl no))
  have active (c) (hot : relevant (observation m q) k (Set.range Y) c) : H c = true := by
    obtain ⟨x,⟨i,rfl⟩,y,⟨j,rfl⟩,conflict⟩ := hot
    have ne : i ≠ j := by
      rintro rfl
      exact Ideal.opposition ok (Set.mem_range_self _) (Set.mem_range_self _) false conflict rfl
    exact Bool.eq_true_of_not_eq_false fun off ↦ Bool.noConfusion
      ((inside i j ne).symm.trans ((outside_iff H k _ _).mpr ⟨c,off,conflict⟩))
  let s := sweep (adjacent q k Y) (List.finRange n)
  obtain ⟨nodup,inj⟩ := (compares q k Y).independent (List.finRange n)
  have le (i : Fin n) : 1 ≤ B * degree μ X H k (Y i) :=
    le_of_not_gt (fun h ↦ valid i (Or.inr h))
  have count : (s.toFinset.card : ℝ) ≤ B+B := by
    calc
      _ = ∑ _i ∈ s.toFinset, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ s.toFinset, B * degree μ X H k (Y i) := Finset.sum_le_sum fun i _ ↦ le i
      _ ≤ (B:ℝ)*2 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (mass_bound μ X H k active inj) (Nat.cast_nonneg _)
      _ = _ := by ring
  rw [List.toFinset_card_of_nodup nodup] at count
  exact_mod_cast count

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact
