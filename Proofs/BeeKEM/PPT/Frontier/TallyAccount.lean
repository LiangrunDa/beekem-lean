module

public import Proofs.BeeKEM.PPT.Frontier.TallyAdjacent
public import Proofs.BeeKEM.PPT.Frontier.TallyDraw
public import Proofs.BeeKEM.PPT.Frontier.TallySum
public import Proofs.BeeKEM.PPT.Frontier.TallyEndpoints

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open Select.Meter (Actor)
open Neighborhood (Coord)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

open Copies

namespace Tally

open MeasureTheory
open Training (side Draws)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {T : Phase.Private.Tagged P bits m q σ r}
    {p : Inputs S W m q r}

open Sampler.Bucket (half half_poly)
open Cslib Turing.MultiTapeTM

abbrev coins (S : Setup P bits) (m q r : Nat → Nat) := width m q (auxWidth S m q r)

def factor (m q : Nat → Nat) (z : Nat) := 2 * half (Copies.seats (m z) (q z))

theorem factor_poly (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (factor m q) :=
  (PolyBound.const 2).mul (half_poly (seats_poly pm pq))

theorem factor_pos (m q : Nat → Nat) (z : Nat) : 0 < factor m q z :=
  Nat.mul_pos (by decide) (Nat.zero_lt_of_lt (Sampler.Bucket.up _))

theorem coins_time (p : Inputs S W m q r) :
    ComputableInPolyTime (coins S m q r) encUnary encUnary :=
  width_time p.size.members p.size.queries (auxWidth_time p)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem account (b : Boxes p) (client : FlexClient (channel S W m) W T) :
    ∃ f : Reader, Efficient f ∧ ∀ z k, 1 ≤ k → k ≤ q z + 2 →
      (factor m q z : ℝ) * gap S W (coins S m q r) f z k =
      totalFlex (Varying.positive q) S T z k -
        totalFlex (Varying.positive q) S (independent S q T) z k := by
  choose h time next using adjacent b client
  let N := auxWidth S m q r
  obtain ⟨f,fast,go⟩ := draw p.size.members p.size.queries (auxWidth_time p) h time
  refine ⟨f,fast,?_⟩
  intro z k lo hi
  let v := fun t : Fin (count (width m q N) z) ↦
    contrast S W z (fun w ↦ f (((z,k),w),toss t))
  let w := fun bit a (t : Fin (count N z)) ↦
    contrast S W z (fun u ↦ h bit (((z,pack m q z k a),u),toss t))
  let X := fun bit ↦ rate S T bit z k
  have eq := signed_sum m q N z v w X (by
    intro bit a t
    by_cases lt : a.val < Copies.seats (m z) (q z)
    · by_cases bit0 : bit.val = 0
      · simp only [v,w,N,go,lt,bit0,ite_true]
      · simp only [v,w,N,go,lt,bit0,ite_true,ite_false,negative]
    simp only [v,N,go,lt,ite_false,nil])
    (fun bit a lt ↦ next bit z k lo hi a lt)
  simp only [X,start,finish] at eq
  rw [total,total,factor,Nat.cast_mul,Nat.cast_ofNat]
  exact eq

end Tally

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
