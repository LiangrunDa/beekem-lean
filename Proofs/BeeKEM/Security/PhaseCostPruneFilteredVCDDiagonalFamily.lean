module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDDiagonal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Diagonal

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

variable {P : Nat → Suite} {bits m q w h r : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (A : Players P bits m q)

noncomputable def localMiss (i d j : Nat) : Amount :=
  Cap.amount q fun z k ↦
    chance (Contact.draw (S z) (bits z) (m z) (q z) (h z))
      (Contact.reader hh K e f A z k j) (q z) k (budget i z) (length m q i d z)

noncomputable def miss (i d : Nat) : Amount :=
  Randomize.avg (Private.count r) (localMiss hh K e S f A i d)

noncomputable def perTape (t : Nat → Nat) (j : Nat) : Amount :=
  Cap.amount q fun z k ↦
    First.expected (Contact.draw (S z) (bits z) (m z) (q z) (h z))
      (Contact.reader hh K e f A z k j) (q z) k (t z)

noncomputable def statistic (t : Nat → Nat) : Amount :=
  Randomize.avg (Private.count r) (perTape hh K e S f A t)

def Adequate : Prop :=
  ∀ d, ∃ i, Accuracy (d+2) (magnitude (miss hh K e S f r A i d))

def Sublinear : Prop :=
  ∃ (a : Nat) (p : Nat → Nat), PolyBound p ∧ ∀ t, PolyBound t →
    ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k →
      (statistic hh K e S f r A t z k)^(a+1) ≤ (p z:ℝ)*(t z:ℝ)^a

theorem miss_nn (i d z k : Nat) : 0 ≤ miss hh K e S f r A i d z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)

theorem stat_nn (t : Nat → Nat) (z k : Nat) : 0 ≤ statistic hh K e S f r A t z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦
    integral_nonneg (fun _ ↦ Nat.cast_nonneg _)) (Nat.cast_nonneg _)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh K e S f r A} {X : Drawers P m q h w}
    (J : Cuts q (fun _ ↦ 1)) (lim : ∀ a j z u, Game.QueryBound (A a j z u) (q z+1))
    (pw : ∀ z, 0 < w z) (src : HeldOut.Exact X S)

theorem markov_avg (i d z k : Nat) :
    budget i z * miss hh K e S f r A i d z k ≤
      2 * statistic hh K e S f r A (length m q i d) z k := by
  unfold miss statistic Randomize.avg
  rw [← mean_scale,← mean_scale]
  apply Common.Sample.mean_le
  intro j
  let a := cap (q z+1) k
  exact markov (Contact.draw (S z) (bits z) (m z) (q z) (h z))
    (Contact.reader hh K e f A z a j.val) (q z) a _ _

include lim src

theorem individual (i d j z k : Nat) :
    loss J hh K e S f (A (cap (q z+1) k) j) X (plans m q i d) pw d z k ≤
      localMiss hh K e S f A i d j z k + 1 /(2:ℝ)^(z+1) + 1 / (scale d z:ℝ) := by
  let a := cap (q z+1) k
  let Y := logs (runs hh K e f (A a j) X) z a
  let φ := Prod.map (X z) id ∘ ticket (bits z) (w z) (q z+1)
  have law : MeasurePreserving φ (finite (Fin (widthOf bits q w z)))
      (Contact.draw (S z) (bits z) (m z) (q z) (h z)) :=
    ((src z).prod (MeasurePreserving.id _)).comp (finite_ticket _ _ _)
  rw [localMiss,Cap.amount,chance_eq law]
  refine le_trans ?_ (trained (width_pos bits q pw z) m q i d z a Y)
  apply Common.Sample.mean_le
  intro s
  refine (Common.Sample.mean_le
    (g := fun _ ↦ risk (plans m q i d z a) a Y s) ?_).trans
      (mean_const ((J z).nonempty (bits z)) _).le
  intro u
  exact test_le k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
    (A a j z) (lim a j z) (J z) u (plans m q i d z a) (src z) (width_pos bits q pw z) s

theorem estimate (i d : Nat)
    (cheap : Accuracy (d+2) (magnitude (miss hh K e S f r A i d))) :
    Accuracy d (magnitude (Randomize.avg (Private.count r) (fun j z k ↦
      loss J hh K e S f (A (cap (q z+1) k) j) X (plans m q i d) pw d z k))) := by
  refine ((cheap.add (BatchFit.tail.accuracy _)).add (inverse d)).mono ?_
  intro z k _
  have nn : 0 ≤ Randomize.avg (Private.count r) (fun j z k ↦
      loss J hh K e S f (A (cap (q z+1) k) j) X (plans m q i d) pw d z k) z k :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ nonneg _ _ _ _ _ _ _ _ _ _ _ _ _)
      (Nat.cast_nonneg _)
  have le := Common.Sample.mean_le (fun j : Fin (Private.count r z) ↦
    individual (hh := hh) (K := K) (e := e) (f := f) J lim pw src i d j.val z k)
  rw [Common.Sample.mean_add,Common.Sample.mean_add,mean_const (Private.positive r z),
    mean_const (Private.positive r z)] at le
  simp only [magnitude]
  rw [abs_of_nonneg nn]
  exact (ENNReal.ofReal_le_ofReal le).trans (ENNReal.ofReal_add_le.trans
    (add_le_add (ENNReal.ofReal_add_le.trans
      (add_le_add (ENNReal.ofReal_le_ofReal (le_abs_self _)) le_rfl)) le_rfl))

theorem Adequate.accuracy (ok : Adequate hh K e S f r A) :
    ∀ d, ∃ i, Accuracy d (magnitude (Randomize.avg (Private.count r) (fun j z k ↦
      loss J hh K e S f (A (cap (q z+1) k) j) X (plans m q i d) pw d z k))) := by
  intro d
  obtain ⟨i,cheap⟩ := ok d
  exact ⟨i,estimate J lim pw src i d cheap⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Diagonal
