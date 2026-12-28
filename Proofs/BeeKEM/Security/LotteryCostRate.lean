module

public import Proofs.BeeKEM.Security.LotteryCostTrial

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

open Cost (Tick)
open Cost.Path (table_value table_steps)
open Select.Meter (Service)
open Meter.Actor (Tagged select)
open Meter.Log (fillBound fill_poly)
open IdealSecret Position MeasureTheory Batch.Path

variable {σ : Type} {P : Suite} {m n q h p u : Nat}

abbrev Backend (P : Suite) (m n q h : Nat) :=
  Draw P m q h → Tick (Service (User m) P n)

variable (A : Tagged P m n q σ) (B : Backend P m n q h) (k : Nat)

def prepay (m q h : Nat) :=
  let N := Wide.count m q h
  3 * (N + (q+1) * (1+2*h*N))

def run (b : Bool) (x : Draw P m q h) (y : Prefix (Bits n) (q+1)) : Tick Bool :=
  let ids := Cost.Path.table fun i ↦ (⟨Derived.tags x i, 3⟩ : Tick _)
  let player := A ids.value
  let ctrl := B x
  let z := trial player.value ctrl.value q k b y
  ⟨z.value, prepay m q h + ids.steps + player.steps + ctrl.steps + z.steps + 6⟩

theorem run_value (b : Bool) (x : Draw P m q h) (y : Prefix (Bits n) (q+1)) :
    (run A B k b x y).value =
      (trial (A (Derived.tags x)).value (B x).value q k b y).value := by
  simp only [run, table_value]

def runBound (m q h p u : Nat) :=
  prepay m q h + fillBound (q+1) 3 + p + u + trialBound m q p u + 6

def Serves (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n) :=
  ∀ x, (B x).value.Implements (D.publicInputs x) (fun a ↦ f x a.op (D.rootOutput x a))

def Cheap (u : Nat) :=
  ∀ x, (B x).steps ≤ u ∧ (B x).value.Within (q+1) u

theorem run_steps {D : Data (User m) (Draw P m q h) P n} {f : Transform (Draw P m q h) n}
    (ok : Serves B D f) (player : Meter.Actor.Fits A p) (serv : Cheap B u)
    (b : Bool) (x : Draw P m q h) (y : Prefix (Bits n) (q+1)) :
    (run A B k b x y).steps ≤ runBound m q h p u := by
  unfold run
  dsimp only
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add
  · apply Nat.add_le_add _ (serv x).1
    apply Nat.add_le_add _ (player _).1
    exact Nat.add_le_add (le_refl _) (table_steps fun _ ↦ le_rfl)
  exact trial_steps _ _ _ k (ok x) (player _).2 (serv x).2 b y

theorem prepay_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ prepay (m z) (q z) (h z)) :=
  let n := sizes_poly pm pq ph
  let one := PolyBound.const 1
  let row := one.add (((PolyBound.const 2).mul ph).mul n)
  (PolyBound.const 3).mul (n.add ((pq.add one).mul row))

theorem run_poly {m q h p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ runBound (m z) (q z) (h z) (p z) (u z)) :=
  let ids := fill_poly (pq.add (PolyBound.const 1)) (PolyBound.const 3)
  (((((prepay_poly pm pq ph).add ids).add pp).add pu).add (trial_poly pm pq pp pu)).add
    (PolyBound.const 6)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit)

noncomputable def rate (b : Bool) : ℝ := ((draws S m q h).prod (block (uniform n) (q+1))).real
  {x | (run A B k b x.1 x.2).value = true}

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem rate_eq {D : Data (User m) (Draw P m q h) P n} {f : Transform (Draw P m q h) n}
    (ok : Serves B D f) (b : Bool) :
    rate A B k S b = Residual.rate (clear q k) D f
      (fun x ↦ select A (Derived.tags x)) k (draws S m q h) b := by
  simp only [rate, run_value]
  exact trial_law q k D f (fun x ↦ (A (Derived.tags x)).value) (fun x ↦ (B x).value)
    (draws S m q h) ok b

theorem gap_eq {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n} {f : Transform (Draw P m q h) n}
    (ok : Serves B (generate m q h hh K e) f) :
    diff (rate A B k S) = Residual.gap (clear q k) hh K e f S (select A) k :=
  congrArg diff (funext (rate_eq A B k S ok))

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit
