module

public import Proofs.BeeKEM.PPT.Frontier.PoolOne

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Window
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Lottery.AddressSampler (rank)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Training.Pool

variable {P : Nat → Suite} {bits m q r N d L : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {A : Type} {enc : A ↪ Word} {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Neighborhood (Coord value Sub)

open scoped ENNReal
open Oracle.RandomBits (clipped_pos clipped_le)

variable {flex : Bool} {X : Players P bits m q r} {k : Nat}
    {a : Fin (Phase.Private.count r z)} {i : Wide.Slot (q z)} {bit : Bool} {j : Draws S m q z}

    {F : Signals S m q r L}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem estimate (lim : Bounded X) (N : Nat → Nat)
    (ready : ∀ a i b j, Good S flex X z (clipped q z k) a i b j →
      Built F flex X z (clipped q z k) a i b j)
    (Y : Players P bits m q (tape S m q r N))
    (agree : ∀ z k a v, Y z (clipped q z k) (Extra.join r (extra S m q N) z (a,v)) = X z k a) :
    let cost := ENNReal.ofReal ((Fintype.card (Key m q L z) : ℝ) / ((N z : ℝ)+1))
    ENNReal.ofReal |Family.cut q (Moving.excluded S (mode S flex m q) Y (sampled F N)) z k -
      unfilled S flex X z k| ≤ (↑(q z + 1 : Nat) : ℝ≥0∞) * (cost + cost) := by
  intro cost
  let j := clipped q z k
  have eq := congrFun (congrFun (collect S (mode S flex m q) (fun y ↦ X y j)
    (fun y ↦ lim y j)) z) j
  dsimp only [Family.cut,Moving.excluded,unfilled]
  rw [EndClient.clip_twice,← eq,Records.loss,Extra.split r (extra S m q N) z]
  have split (a : Fin (Phase.Private.count r z)) :
      (mean fun v ↦ ∑ i, diff (Groups.publicMiss (pos z) (S.K z) (S.e z)
        (mode S flex m q z) j (Y z j (Extra.join r (extra S m q N) z (a,v))) i (S.S z)
          (sampled F N z j (Extra.join r (extra S m q N) z (a,v)) i))) =
      ∑ i : Wide.Slot (q z), mean fun v : Fin ((2 ^ width S m q z)^(N z)) ↦
        diff (Groups.publicMiss (pos z) (S.K z) (S.e z) (mode S flex m q z)
          j (X z j a) i (S.S z) (fun x ↦ Every (Q := q z) (pos z) j x ∧ found F z j a i (N z) v x)) := by
    have same (v) : Y z j (Extra.join r (extra S m q N) z (a,v)) = X z j a := by
      have rfl' := agree z j a v
      rw [show clipped q z j = j from EndClient.clip_twice ..] at rfl'
      exact rfl'
    unfold sampled
    simp only [same,label,Sampler.ticket_join]
    rw [Phase.Learning.mean_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Sampler.mean_equiv (Sampler.code (width S m q) N z)
      (fun v ↦ diff (Groups.publicMiss (pos z) (S.K z) (S.e z) (mode S flex m q z)
        j (X z j a) i (S.S z) (fun x ↦ Every (Q := q z) (pos z) j x ∧ found F z j a i (N z) v x)))
  rw [show clipped q z k = j from rfl]
  simp_rw [split]
  apply Records.mean_bound (Phase.Private.positive r z)
  exact fun a i ↦ (one_bound (N z) (ready a i)).trans (le_add_right le_rfl)

theorem close {x : Residual.Amount} (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L)
    (lim : Bounded X) (ready : Supports F flex X)
    (step : ∀ e,
      let N := FairRows.trialsBase e
      ∃ Y : Players P bits m q (tape S m q r N),
        (∀ z k a v, Y z (clipped q z k) (Extra.join r (extra S m q N) z (a,v)) = X z k a) ∧
        Residual.Close x (Family.cut q (Moving.excluded S (mode S flex m q) Y (sampled F N)))) :
    Residual.Close x (unfilled S flex X) := by
  obtain ⟨b,n,poly⟩ := pL.mul ((pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1)))
  refine converge pq fun a ↦ ?_
  obtain ⟨Y,agree,near⟩ := step (a+b)
  refine ⟨b,_,near,?_⟩
  filter_upwards [ready,Filter.eventually_ge_atTop n] with z good large
  intro k low
  have bound := estimate (k := k) lim (FairRows.trialsBase (a+b))
    (good _ (clipped_pos q z low) (clipped_le q z k)) Y agree
  have le : Fintype.card (Key m q L z) ≤ (z+1)^b := by
    rw [card_key]
    exact (poly z large).trans (Nat.pow_le_pow_left (Nat.le_succ z) b)
  have cast : (Fintype.card (Key m q L z) : ℝ) ≤ ((z : ℝ)+1)^b := by exact_mod_cast le
  simp only [FairRows.trialsBase,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at bound
  rw [Nat.cast_add,Nat.cast_one]
  have mono := ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right cast (by positivity : 0 ≤ ((z:ℝ)+1)^(a+b)+1))
  exact bound.trans (mul_le_mul_right (add_le_add mono mono) _)

end Training.Pool

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
