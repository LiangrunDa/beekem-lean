module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDIdealMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training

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

variable {P : Suite} {m q W B t w k h a : Nat}
    (C : Plan m q B W) (k : Nat) (Y : Fin w → Trace m)

def union (C : Plan m q B W) (k : Nat) (Y : Fin t → Trace m) : Online m q B :=
  (C.field.data Y (C.label k t Y) (Common.all m)).unionTable

def train (P : Suite) (h : Nat) (pw : 0 < w) (t i : Nat) : Policy P m q h B :=
  install P h C.pos C.field (union C k fun j ↦ Y (Learning.select pw t i j))

theorem train_eq (pw : 0 < w) (s : Fin (w ^ t)) :
    train C k Y P h pw t s.val =
      install P h C.pos C.field (union C k (list Y s)) := by
  rw [train,select_eq pw]
  rfl

def Works (E : Fin w → Bool) (t : Nat) : Prop :=
  ∀ f : Fin t → Fin w, (∀ j, E (f j) = false) →
    (C.field.data (Y ∘ f) (C.label k t (Y ∘ f)) (Common.all m)).WalletPairs k

def missed (a : Code m q B W) : Set (Fin w) :=
  {i | ¬∃ j, Between C.field k (decode a) j (Y i)}

noncomputable def risk (s : Fin (w^t)) : ℝ :=
  (finite (Fin w)).real (missed C k Y (encode W (union C k (list Y s))))

variable {C k Y} {E : Fin w → Bool}

theorem portion (E : Fin w → Bool) :
    Tally.portion E = (finite (Fin w)).real {i | E i = true} := by
  rw [Learning.rate_eq,Tally.portion,Fintype.card_fin]
  rfl

theorem Works.bound (pw : 0 < w) (pa : 0 < a) (r : Nat)
    (ok : Works C k Y E (a*(Teach.capacity m q B W+r))) :
    mean (risk (t := a*(Teach.capacity m q B W+r)) C k Y) ≤
      ↑(a*(Teach.capacity m q B W+r)) * Tally.portion E + 1 / (2:ℝ)^r + 1 / (a:ℝ) := by
  classical
  have prob : IsProbabilityMeasure (finite (Fin w)) := by
    constructor
    simp [finite,Measure.uniformOfFinset_apply,ENNReal.div_self,pw.ne']
  let l := a*(Teach.capacity m q B W+r)
  let bad := {i | E i = true}
  let price := {s : Fin (w^l) | Teach.spoilt bad id s}.indicator (fun _ ↦ (1 : ℝ))
  have eq : Matched (finite (Fin w)) id id := fun _ ↦ rfl
  rw [portion E]
  refine le_trans (generalize pw pa (code_size m q B W).le eq (missed C k Y) r
    (fun s ↦ encode W (union C k (list Y s))) price
    (fun s ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s) ?_)
    (add_le_add (add_le_add (Teach.train_bad pw bad id l) le_rfl) le_rfl)
  intro s j miss
  apply le_of_eq
  symm
  apply Set.indicator_of_mem
  by_contra no
  have inside (u : Fin l) : E (finFunctionFinEquiv.symm s u) = false :=
    Bool.eq_false_iff.mpr fun yes ↦ no ⟨u,yes⟩
  have valid := ok (finFunctionFinEquiv.symm s) inside
  exact miss ⟨_,(Prune.between_iff k).mpr (union_between valid j)⟩

variable {n : Nat} [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {X : Fin w → Draw P m q h} {S : Sources P Unit}

theorem test_le (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (lim : ∀ t, Game.QueryBound (A t) (q+1)) (J : Partition (q+1) 1) (u : Seed n 1 (q+1))
    (C : Plan m q B W)
    (src : MeasurePreserving X (finite (Fin w)) (draws S m q h))
    (pw : 0 < w*2^(n*(q+1))) (s : Fin ((w*2^(n*(q+1)))^t)) :
    let a := cap (q+1) k
    let Y := fun i : Seed n w (q+1) ↦ Joint.run a G f A (sample X i) false
    Pack.Profile.missed (Policy.profile (fun _ ↦ train C a Y P h pw t s.val)) k G f
      (fun t ↦ stage J k u (A t)) S ≤ risk C a Y s := by
  intro a Y
  rw [train_eq C a Y pw s]
  let D := union C a (list Y s)
  let bad := {y : Joint.Pair m | ¬∃ i, Between C.field a (decode (encode W D)) i (y false)}
  have sub : {ω | ¬(Policy.profile (fun _ ↦ install P h C.pos C.field D) ω.1).Qualifies k
      (Pack.Block.ideal k G f (fun t ↦ stage J k u (A t)) ω)} ⊆
      Joint.run a G f A ⁻¹' bad := by
    rintro ω no ⟨i,hit⟩
    exact no (Ideal.admits k G f A lim J u C.pos C.field D ω ⟨i,(Prune.between_iff a).mp hit⟩)
  refine le_trans (measureReal_mono sub) ?_
  rw [Joint.joint_law a G f A src lim bad]
  exact le_rfl

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training
