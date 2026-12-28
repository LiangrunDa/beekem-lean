module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDIdealPlan
public import Proofs.BeeKEM.Security.PhaseCostByKeyMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Ideal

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
open Pack (Online)
open Pack.Keyed (Policy)

section Local

variable {P : Suite} {n m q h k w W B : Nat}

theorem preserve {F : Feature m q W} {D : Online m q B} {i : Fin B}
    {x y : Trace m} (dag : y.dag = x.dag) (log : y.log = x.log)
    (ok : Between F k D i x) : Between F k D i y := by
  rcases x with ⟨a,b,_,_⟩
  rcases y with ⟨c,d,_,_⟩
  change c = a at dag
  change d = b at log
  subst c d
  exact ⟨ok.initial,ok.row,ok.wallet⟩

variable (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (lim : ∀ t, Game.QueryBound (A t) (q+1)) (J : Partition (q+1) 1) (u : Seed n 1 (q+1))
    (pos : 0 < B) (F : Feature m q W) (D : Pack.Online m q B)

include lim

theorem admits (ω : Coins (Draw P m q h) (Bits n))
    (ok : ∃ i, Between F (cap (q+1) k) D i
      (Joint.run (cap (q+1) k) G f A ω false)) :
    (Policy.profile (fun _ ↦ install P h pos F D) ω.1).Qualifies k
      (Pack.Block.ideal k G f (fun t ↦ stage J k u (A t)) ω) := by
  obtain ⟨i,hx⟩ := ok
  let y := Joint.run k G f (fun t ↦ stage J k u (A t)) ω false
  have eq : Joint.run (cap (q+1) k) G f A ω false = Joint.run k G f A ω false := by
    unfold Joint.run
    rw [(capped G f (lim _)).same k]
  have a := Sampling.Home.whole G f (lim (Derived.tags ω.1)) k J u ω false
  have len : (Joint.run k G f A ω false).log.length ≤ q+1 :=
    (lim _).length (G.derived f).game k (fun _ ↦ false) ω
  rw [eq] at hx
  have yes : Between F k D i y :=
    preserve (x := Joint.run k G f A ω false) (y := y) a.1 (a.2.1.trans (Sampling.Home.keep _ (by rw [Nat.zero_add]; exact len)))
      ((Cap.between_iff len).mpr hx)
  have real : Replayed y := Replayed.derived _ _ _ _ _ _ _
  exact ⟨i,yes.valid real⟩

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {X : Fin w → Draw P m q h} {S : Sources P Unit}

theorem missing
    (src : MeasurePreserving X (Lottery.AddressSampler.finite (Fin w)) (draws S m q h))
    (E : Seed n w (q+1) → Bool)
    (ok : ∀ j, E j = false → ∃ i, Between F (cap (q+1) k) D i
      (Joint.run (cap (q+1) k) G f A (sample X j) false)) :
    Pack.Profile.missed (Policy.profile (fun _ ↦ install P h pos F D)) k G f
      (fun t ↦ stage J k u (A t)) S ≤ Tally.portion E := by
  let a := cap (q+1) k
  let bad := {y : Joint.Pair m | ¬∃ i, Between F a D i (y false)}
  have sub : {ω | ¬(Policy.profile (fun _ ↦ install P h pos F D) ω.1).Qualifies k
      (Pack.Block.ideal k G f (fun t ↦ stage J k u (A t)) ω)} ⊆
      Joint.run a G f A ⁻¹' bad :=
    fun ω no good ↦ no (admits k G f A lim J u pos F D ω good)
  refine le_trans (measureReal_mono sub) ?_
  rw [Joint.joint_law a G f A src lim bad]
  have part : Tally.portion E =
      (Lottery.AddressSampler.finite (Seed n w (q+1))).real {i | E i = true} := by
    rw [Learning.rate_eq,Tally.portion,Fintype.card_fin]
    rfl
  rw [part]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact fun i hi ↦ Bool.eq_true_of_not_eq_false fun h ↦ hi (ok _ h)

end Local

variable {P : Nat → Suite} {bits m q h w B : Nat → Nat}

def build (P : Nat → Suite) (bits h : Nat → Nat) (pos : ∀ z, 0 < B z)
    (a : Pages m q B) : ByKey.Original P bits m q h (fun _ ↦ 1) B :=
  fun z k _ ↦ install (P z) (h z) (pos z) (observation (m z) (q z)) (decode (get a z k))

theorem reads (J : Cuts q (fun _ ↦ 1)) (pos : ∀ z, 0 < B z) (a : Pages m q B)
    (A : Derived.Actors P bits m q) :
    ByKey.Reads J (ByKey.lift (build P bits h pos a)) A :=
  ByKey.reads_all J _ A fun _ _ _ _ ↦ rfl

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
    (lim : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (src : HeldOut.Exact X S) (pw : ∀ z, 0 < w z)
    (pos : ∀ z, 0 < B z)

include lim src pw

theorem Paint.low (ok : Paint m q B (runs hh K e f A X)) :
    ∃ a, ByKey.Low J (ByKey.lift (build P bits h pos a)) hh K e S f A := by
  obtain ⟨a,E,rare,cert⟩ := ok.choose
  refine ⟨a,((Risk.count_iff E (Ordinary.positive bits q pw)).mpr rare).mono ?_⟩
  intro z k hk
  let U := ByKey.lift (build P bits h pos a)
  let err := Tally.portion (E z (cap (q z+1) k))
  have le : ByKey.averageMiss J U hh K e S f A z k ≤ err := by
    refine (Sample.mean_le (g := fun _ ↦ err) ?_).trans
      (mean_const ((J z).nonempty (bits z)) err).le
    intro d
    exact missing k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (A z)
      (lim z) (J z) d (pos z) (observation _ _) (decode (get a z k)) (src z)
      (E z (cap (q z+1) k)) (fun i hi ↦ cert z k hk _ ⟨i,hi,rfl⟩)
  have nonneg : 0 ≤ ByKey.averageMiss J U hh K e S f A z k :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)
  apply ENNReal.ofReal_le_ofReal
  exact (abs_of_nonneg nonneg).le.trans (le.trans (le_abs_self err))

theorem Width.low (ok : Width m q B (runs hh K e f A X)) :
    ∃ a, ByKey.Low J (ByKey.lift (build P bits h (fun z ↦ positive (B z)) a)) hh K e S f A :=
  Paint.low J lim src pw (fun z ↦ positive (B z)) ok.paint

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Ideal
