module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDMain
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredTally

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Ordinary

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

section One

variable {P : Suite} {m q h n k w : Nat}

def observation (m q : Nat) : Feature m q 1 := ⟨fun _ _ ↦ 0⟩

def kept (q k : Nat) (Y : Fin w → Joint.Pair m) (E : Fin w → Bool) : Set (Trace m) :=
  {v | Game.Accept k true v ∧ possible q k v = true ∧
    ∃ i, E i = false ∧ ∃ b, Y i b = v}

theorem included {Y : Fin w → Joint.Pair m} {E : Fin w → Bool} {i : Fin w}
    (inside : E i = false) : Eligible q k (kept q k Y E) (Y i) :=
  fun b win yes ↦ ⟨win,yes,i,inside,b,rfl⟩

theorem sparse_sub {B W : Nat} {xs ys : Set (Trace m)} {F : Feature m q W}
    (h : sparse F k xs B) (sub : ys ⊆ xs) : sparse F k ys B := by
  refine Thin.fewer h ?_ ?_
  · rintro _ _ ⟨v,mem,hv⟩
    exact ⟨v,sub mem,hv⟩
  rintro c ⟨v,hv,u,hu,hit⟩
  exact ⟨v,sub hv,u,sub hu,hit⟩

noncomputable def miss (q k : Nat) (Y : Fin w → Joint.Pair m) (xs : Set (Trace m)) :
    Fin w → Bool := by
  classical
  exact fun i ↦ decide (¬ Eligible q k xs (Y i))

theorem missed (q k : Nat) (Y : Fin w → Joint.Pair m) (xs : Set (Trace m)) (i : Fin w) :
    miss q k Y xs i = true ↔ ¬ Eligible q k xs (Y i) := by
  classical
  simp [miss]

theorem omit_self (q k : Nat) (Y : Fin w → Joint.Pair m) (xs : Set (Trace m)) :
    kept q k Y (miss q k Y xs) ⊆ xs := by
  rintro _ ⟨win,yes,i,inside,b,rfl⟩
  have pass : Eligible q k xs (Y i) := by
    rw [← Bool.not_eq_true,missed] at inside
    exact Classical.not_not.mp inside
  exact pass b win yes

theorem portion_le {g f : Fin w → Bool} (sub : ∀ i, g i = true → f i = true) :
    Tally.portion g ≤ Tally.portion f := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  exact Finset.card_le_card (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    sub i (Finset.mem_filter.mp hi).2⟩)

theorem exists_le {a : Fin w → ℝ} {x : ℝ} (pos : 0 < w) (avg : mean a ≤ x) :
    ∃ i, a i ≤ x := by
  obtain ⟨i,_,lo⟩ := Finset.exists_min_image Finset.univ a
    ⟨⟨0,pos⟩,Finset.mem_univ _⟩
  exact ⟨i, (mean_const pos (a i)).ge.trans
    ((Sample.mean_le fun j ↦ lo j (Finset.mem_univ _)).trans avg)⟩

variable (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (lim : ∀ t, Game.QueryBound (A t) (q+1)) (J : Partition (q+1) 1) (u : Seed n 1 (q+1))

include lim

theorem eligible (xs : Set (Trace m)) (ω : Coins (Draw P m q h) (Bits n)) :
    Eligible q k xs (Joint.run k G f (fun t ↦ stage J k u (A t)) ω) ↔
      Eligible q k xs (Joint.run k G f A ω) := by
  unfold Eligible
  apply forall_congr'
  intro b
  let X := A (Derived.tags ω.1)
  let run := fun Y ↦ (G.derived f).game.run Y k (fun _ ↦ b) ω
  have hit : Game.Accept k true (Public.visible (run (stage J k u X))) ↔
      Game.Accept k true (Public.visible (run X)) :=
    (Sampling.Home.whole G f (lim _) k J u ω b).score
  rw [show Game.Accept k true (Joint.run k G f (fun t ↦ stage J k u (A t)) ω b) ↔
      Game.Accept k true (Joint.run k G f A ω b) from hit]
  apply imp_congr_right
  intro win
  have eq : Joint.run k G f (fun t ↦ stage J k u (A t)) ω b = Joint.run k G f A ω b :=
    Sampling.Home.agree_score G f (lim _) k J u ω b win
  rw [eq]

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {X : Fin w → Draw P m q h} {S : Sources P Unit}

theorem portion
    (src : MeasurePreserving X (Lottery.AddressSampler.finite (Fin w)) (draws S m q h))
    (xs : Set (Trace m)) :
    (law (draws S m q h) (uniform n)).real {ω |
      ¬ Eligible q k xs (Joint.run k G f (fun t ↦ stage J k u (A t)) ω)} =
    Tally.portion (miss q k (fun i : Seed n w (q+1) ↦ Joint.run k G f A (sample X i)) xs) := by
  let E := {y : Joint.Pair m | ¬ Eligible q k xs y}
  let Y := fun i : Seed n w (q+1) ↦ Joint.run k G f A (sample X i)
  have first : {ω | ¬ Eligible q k xs (Joint.run k G f (fun t ↦ stage J k u (A t)) ω)} =
      Joint.run k G f A ⁻¹' E := by
    ext ω
    exact not_congr (eligible k G f A lim J u xs ω)
  have last : Y ⁻¹' E = {i | miss q k Y xs i = true} := by
    ext i
    exact (missed _ _ _ _ i).symm
  rw [first,Joint.joint_law k G f A src lim E]
  change (Lottery.AddressSampler.finite _).real (Y ⁻¹' E) = _
  rw [last,Tally.portion,Fintype.card_fin]
  exact Learning.rate_eq _

end One

section Family

variable {P : Nat → Suite} {bits m q h w : Nat → Nat}

def runs (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (X : Drawers P m q h w)
    (z k : Nat) (i : Fin (widthOf bits q w z)) : Joint.Pair (m z) :=
  Joint.run k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (A z) (sample (X z) i)

abbrev Flags (bits q w : Nat → Nat) := ∀ z, Nat → Fin (widthOf bits q w z) → Bool

abbrev Pairs (bits m q w : Nat → Nat) :=
  ∀ z, Nat → Fin (widthOf bits q w z) → Joint.Pair (m z)

def FiniteWidth (m q : Nat → Nat) (Y : Pairs bits m q w) : Prop :=
  ∃ (B : Nat → Nat) (E : Flags bits q w), PolyBound B ∧ Risk.SmallCount q E ∧
    ∀ z k, 1 ≤ k → k ≤ q z+2 →
      sparse (observation (m z) (q z)) k (kept (q z) k (Y z k) (E z k)) (B z)

theorem positive (bits q : Nat → Nat) (pw : ∀ z, 0 < w z) (z : Nat) :
    0 < Fintype.card (Fin (widthOf bits q w z)) := by
  rw [Fintype.card_fin]
  exact width_pos bits q pw z

theorem no_loss {Y : Pairs bits m q w} {B : Nat → Nat} (poly : PolyBound B)
    (tight : ∀ z k, 1 ≤ k → k ≤ q z+2 →
      sparse (observation (m z) (q z)) k (kept (q z) k (Y z k) (fun _ ↦ false)) (B z)) :
    FiniteWidth m q Y := by
  refine ⟨B,fun _ _ _ ↦ false,poly,?_,tight⟩
  exact fun _ ↦ ⟨0,fun _ _ _ _ _ ↦ by simp [Tally.yes]⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {X : Drawers P m q h w}
    (J : Cuts q (fun _ ↦ 1))
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (src : HeldOut.Exact X S) (pw : ∀ z, 0 < w z)

include lim src

theorem stage_eq (z k : Nat) (u : Seeds bits q (fun _ ↦ 1) z) (xs : Set (Trace (m z))) :
    (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
      {ω | ¬ Eligible (q z) k xs (Joint.outputs J hh K e f A z k u ω)} =
      Tally.portion (miss (q z) k (runs hh K e f A X z k) xs) :=
  portion k _ _ _ (lim z) (J z) u (src z) xs

include pw

theorem finite_iff :
    FiniteWidth m q (runs hh K e f A X) ↔
    Effective J hh K e S f A (Peel.Product.Rows.fields bits m q (fun _ ↦ 1)) := by
  let Y := runs hh K e f A X
  constructor
  · rintro ⟨B,E,poly,rare,good⟩
    refine ⟨B,_,poly,(Risk.count_iff E (positive bits q pw)).mpr rare,?_⟩
    intro z k lo up
    refine ⟨fun _ ↦ Tally.portion (E z k), fun u ↦ ?_,?_⟩
    · let xs := kept (q z) k (Y z k) (E z k)
      refine ⟨xs,⟨fun _ h ↦ h.2.1,good z k lo up⟩,?_⟩
      rw [stage_eq J lim src]
      apply portion_le
      intro i failed
      by_contra h
      exact (missed _ _ _ _ i).mp failed (included (Bool.eq_false_iff.mpr h))
    rw [mean_const ((J z).nonempty (bits z)),Cap.amount,cap,min_eq_left up]
  rintro ⟨B,err,poly,⟨ε,small,bound⟩,support⟩
  have one (z k : Nat) : ∃ E : Fin (widthOf bits q w z) → Bool,
      1 ≤ k → k ≤ q z+2 →
      sparse (observation (m z) (q z)) k (kept (q z) k (Y z k) E) (B z) ∧
      Tally.portion E ≤ err z k := by
    by_cases h : 1 ≤ k ∧ k ≤ q z+2
    · obtain ⟨a,each,price⟩ := support z k h.1 h.2
      obtain ⟨u,le⟩ := exists_le ((J z).nonempty (bits z)) price
      obtain ⟨xs,⟨_,ok⟩,misses⟩ := each u
      rw [stage_eq J lim src] at misses
      exact ⟨_,fun _ _ ↦ ⟨sparse_sub ok (omit_self _ _ _ _),misses.trans le⟩⟩
    exact ⟨fun _ ↦ false,fun lo up ↦ False.elim (h ⟨lo,up⟩)⟩
  choose E ready using one
  refine ⟨B,E,poly,(Risk.count_iff E (positive bits q pw)).mp ?_,
    fun z k lo up ↦ (ready z k lo up).1⟩
  refine ⟨ε,small,fun z k hk ↦ le_trans ?_ (bound z _ (cap_pos (q z+1) hk))⟩
  have le := (ready z _ (cap_pos _ hk) (cap_le (q z+1) k)).2
  apply ENNReal.ofReal_le_ofReal
  have nonneg : 0 ≤ Tally.portion (E z (cap (q z+1) k)) := by unfold Tally.portion; positivity
  rw [Cap.amount,abs_of_nonneg nonneg]
  exact le.trans (le_abs_self _)

theorem adequate (pm : PolyBound m) (pq : PolyBound q)
    (ok : FiniteWidth m q (runs hh K e f A X)) :
    Adequate (base bits _ pm pq) J hh K e S f A :=
  Effective.adequate (reader bits _) pm pq (PolyBound.const 1) (fast bits _ m q)
    lim ((finite_iff J lim src pw).mp ok)

end Family

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Ordinary
