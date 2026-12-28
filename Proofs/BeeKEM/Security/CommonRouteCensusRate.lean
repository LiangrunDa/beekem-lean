module

public import Proofs.BeeKEM.Security.CommonRouteCensusEvent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open Mass (Admits Hit tracked positive)
variable (R : Branch P m q h X) (J : X → Design m q k L M) (p : Residual.Rule m)
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

noncomputable def hit (b : Bool) : ℝ :=
  (law (draws S m q h) (uniform n)).real
    (test D f (tracked A) k (fun x ↦ Hit (J (R x)).ok p) b)

noncomputable def miss (b : Bool) : ℝ :=
  (law (draws S m q h) (uniform n)).real
    (test D f A k (fun x t ↦ p (positive t) = true ∧ (J (R x)).ok (positive t) = false) b)

noncomputable def penalty : ℝ :=
  miss R J p D f A S false +
    max 0 (diff (Mass.active p D f (fun x ↦ A (Derived.tags x)) k (draws S m q h)))

theorem nonneg : 0 ≤ penalty R J p D f A S :=
  add_nonneg measureReal_nonneg (le_max_left ..)

theorem penalty_all :
    penalty R J (Mass.any m) D f A S = miss R J (Mass.any m) D f A S false := by
  have eq (b : Bool) :
      Mass.event D f (fun x ↦ A (Derived.tags x)) k
        (fun t ↦ Mass.any m (positive t) = true) b = Set.univ := by
    ext w; simp [Mass.event, Mass.any]
  simp only [penalty, diff, Mass.active, eq, sub_self, max_self, add_zero]

theorem rate_le (permitted : Admits p k) (b : Bool) :
    missed R J D f A S b ≤ miss R J p D f A S b := by
  refine measureReal_mono ?_
  intro w hw
  let t := Public.visible ((D.derived f).game.run (A (Derived.tags w.1)) k (fun _ ↦ b) w)
  change Game.Accept k true t ∧ (J (R w.1)).ok t = false at hw
  change p (positive t) = true ∧ (J (R w.1)).ok (positive t) = false
  have eq : positive t = t := by
    have yes : t.guess = true := hw.1.2
    rw [positive, ← yes]
  rw [eq]
  exact ⟨permitted _ hw.1,hw.2⟩

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem partition (b : Bool) :
    miss R J p D f A S b + hit R J p D f A S b =
      Mass.active p D f (fun x ↦ A (Derived.tags x)) k (draws S m q h) b := by
  let U := test D f A k
    (fun x t ↦ p (positive t) = true ∧ (J (R x)).ok (positive t) = false) b
  let V := test D f (tracked A) k (fun x ↦ Hit (J (R x)).ok p) b
  have disj : Disjoint U V := by
    refine Set.disjoint_left.mpr ?_
    intro w hu hv
    simp only [U, V, test, Set.mem_ofPred_eq, tracked, Mass.visible, Hit] at hu hv
    exact Bool.false_ne_true (hu.2.symm.trans hv.2)
  have union : U ∪ V = Mass.event D f (fun x ↦ A (Derived.tags x)) k
      (fun t ↦ p (positive t) = true) b := by
    ext w
    simp only [Set.mem_union, U, V, test, tracked, Mass.event, Set.mem_ofPred_eq, Mass.visible, Hit]
    generalize Public.visible ((D.derived f).game.run (A (Derived.tags w.1)) k (fun _ ↦ b) w) = t
    cases e : (J (R w.1)).ok (positive t) <;> simp [show (positive t).guess = true by rfl]
  exact (measureReal_union disj (measurable _ _ _ _ _ _)).symm.trans (congrArg _ union)

theorem transfer (permitted : Admits p k) :
    |diff (missed R J D f A S)| ≤
      penalty R J p D f A S + |diff (hit R J p D f A S)| := by
  have lo (b : Bool) : 0 ≤ missed R J D f A S b := measureReal_nonneg
  change |missed R J D f A S true - missed R J D f A S false| ≤ _
  rw [abs_sub_le_iff]
  constructor
  · have active_le := le_max_right (0 : ℝ)
      (diff (Mass.active p D f (fun x ↦ A (Derived.tags x)) k (draws S m q h)))
    have hit_le := neg_le_abs (diff (hit R J p D f A S))
    unfold penalty
    unfold diff at *
    linarith only [partition R J p D f A S true, partition R J p D f A S false, active_le, hit_le,
      rate_le R J p D f A S permitted true, lo false]
  · exact (sub_le_self _ (lo true)).trans <| (rate_le R J p D f A S permitted false).trans
      ((le_add_of_nonneg_right (le_max_left ..)).trans (le_add_of_nonneg_right (abs_nonneg _)))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census
