module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredBlendFamily
public import Proofs.BeeKEM.Security.PhaseLearningPruneTallyFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Risk

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open scoped ENNReal
open Lottery.Retry (hits)

section Count

variable {u v : Nat} {α : Type*} [Fintype α]

theorem portion_two (p : Fin u × Fin v → Bool) :
    Tally.portion p = mean fun i ↦ Learning.rate (fun j ↦ p (i,j)) := by
  simp only [Tally.portion,Tally.yes,mean,Learning.rate,hits,Finset.natCast_card_filter,
    Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← Finset.sum_div]
  rw [div_div,mul_comm (v : ℝ)]

theorem numeric (p : α → Bool) (pos : 0 < Fintype.card α) (z d : Nat) :
    (z : ℝ≥0∞)^d * ENNReal.ofReal |Tally.portion p| ≤ 1 ↔
      z^d * (Tally.yes p).card ≤ Fintype.card α := by
  unfold Tally.portion
  rw [abs_of_nonneg (by positivity),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ z),
    ← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_one,← mul_div_assoc,
    div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast Iff.rfl

variable {U : Nat → Type*} [∀ z, Fintype (U z)] {q : Nat → Nat}

def SmallCount (q : Nat → Nat) (p : ∀ z, Nat → U z → Bool) : Prop :=
  ∀ d : Nat, ∃ l : Nat, ∀ z ≥ l, ∀ k : Nat, 1 ≤ k → k ≤ q z+2 →
    z^d * (Tally.yes (p z k)).card ≤ Fintype.card (U z)

theorem count_iff (p : ∀ z, Nat → U z → Bool) (pos : ∀ z, 0 < Fintype.card (U z)) :
    UniformSmall (magnitude (Cap.amount q (fun z k ↦ Tally.portion (p z k)))) ↔
      SmallCount q p := by
  simp only [UniformSmall.iff_accuracy,Accuracy,magnitude,Cap.amount,numeric _ (pos _)]
  constructor
  · intro ok d
    obtain ⟨l,le⟩ := ok d
    refine ⟨l,fun z hz k hk up ↦ ?_⟩
    have h := le z hz k hk
    rwa [cap,min_eq_left up] at h
  intro ok d
  obtain ⟨l,le⟩ := ok d
  exact ⟨l,fun z hz k hk ↦ le z hz _ (cap_pos _ hk) (cap_le _ _)⟩

end Count

section Pair

variable {m : Nat}

def excess (q k : Nat) (test : Trace m → Bool) (v : Trace m) :=
  verdict k v && possible q k v && !(test v)

def warning (q k : Nat) (test : Trace m → Bool) (a : Joint.Pair m) :=
  excess q k test (a true) || excess q k test (a false)

theorem warning_iff (q k : Nat) {E : Trace m → Prop} {test : Trace m → Bool}
    (correct : ∀ v, test v = true ↔ E v) (a : Joint.Pair m) :
    warning q k test a = true ↔ ¬ Eligible q k {v | E v} a := by
  have one (v : Trace m) : excess q k test v = true ↔
      Game.Accept k true v ∧ possible q k v = true ∧ ¬ E v := by
    have win : verdict k v = true ↔ Game.Accept k true v := by
      simp only [Game.Accept,verdict,Bool.and_eq_true,Cost.check_iff]
    rw [excess,Bool.and_eq_true,Bool.and_eq_true,win,Bool.not_eq_true',← Bool.not_eq_true,
      correct,and_assoc]
  rw [warning,Bool.or_eq_true,one,one]
  constructor
  · rintro (⟨w,p,h⟩ | ⟨w,p,h⟩) ok
    · exact h (ok true w p)
    · exact h (ok false w p)
  intro no
  by_contra neither
  apply no
  intro b w p
  by_contra bad
  cases b with
  | true => exact neither (Or.inl ⟨w,p,bad⟩)
  | false => exact neither (Or.inr ⟨w,p,bad⟩)

end Pair

abbrev Test (m : Nat → Nat) := ∀ z, Nat → Trace (m z) → Bool

abbrev Address (bits q N w : Nat → Nat) (z : Nat) :=
  Seeds bits q N z × Fin (widthOf bits q w z)

variable {P : Nat → Suite} {bits m q N w h : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (X : Drawers P m q h w)
    (test : Test m)

def ballot (z k : Nat) (i : Address bits q N w z) :=
  warning (q z) k (test z k) (Joint.records J hh K e f A X z k i.1 i.2)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {J hh K e S f A X test} {E : Condition m}
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (src : HeldOut.Exact X S) (pw : ∀ z, 0 < w z)
    (correct : ∀ z k v, test z k v = true ↔ E z k v)

include lim src correct

theorem misses_eq (z k : Nat) :
    misses J hh K e S f A E z k = Tally.portion (ballot J hh K e f A X test z k) := by
  rw [misses,portion_two]
  apply congrArg mean
  funext u
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let B := fun a ↦ stage (J z) k u (A z a)
  let T := {a : Joint.Pair (m z) | warning (q z) k (test z k) a = true}
  have same : {ω | ¬ Eligible (q z) k {v | E z k v} (Joint.outputs J hh K e f A z k u ω)} =
      Joint.run k D (f z) B ⁻¹' T := by
    ext ω
    exact (warning_iff _ _ (correct z k) (Joint.outputs J hh K e f A z k u ω)).symm
  rw [same,Joint.joint_law k D (f z) B (src z) (fun a ↦ stage_limit k (J z) u (lim z a)) T]
  exact Learning.rate_eq _

include pw

theorem rare_iff :
    Rare J hh K e S f A E ↔ SmallCount q (ballot J hh K e f A X test) := by
  have eq : misses J hh K e S f A E =
      fun z k ↦ Tally.portion (ballot J hh K e f A X test z k) :=
    funext fun z ↦ funext fun k ↦ misses_eq lim src correct z k
  rw [Rare,eq]
  apply count_iff
  intro z
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_pos ((J z).nonempty _) (width_pos bits q pw z)

omit correct

def counts (m s : Nat → Nat) (r : Nat) : Test m :=
  fun z _ v ↦ decide (Local.count v ≤ s z ∨
    (Changes.exposed v).card + (Changes.issued v).card ≤ r)

theorem counted_iff (s : Nat → Nat) (r : Nat) :
    Blend.Counted J hh K e S f A s r ↔
      SmallCount q (ballot J hh K e f A X (counts m s r)) :=
  rare_iff lim src pw (fun _ _ _ ↦ decide_eq_true_iff)

theorem adequate_of_count {s : Nat → Nat} {r : Nat} (pm : PolyBound m) (pq : PolyBound q)
    (power : PolyBound (fun z ↦ 2^s z))
    (ok : SmallCount q (ballot J hh K e f A X (counts m s r))) :
    Adequate (Blend.base bits N s pm pq power) J hh K e S f A :=
  Blend.of_counted bits N s pm pq power lim ((counted_iff lim src pw s r).mpr ok)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Risk
