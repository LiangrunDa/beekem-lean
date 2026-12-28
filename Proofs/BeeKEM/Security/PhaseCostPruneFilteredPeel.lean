module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredTasks
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredAdequate
public import Proofs.BeeKEM.Security.PhaseCostPrunePeelFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Rounds

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

theorem extra (x : Nat) : (Polar.blocks x+1)*x < 2 ^ Polar.blocks x := by
  let b := Nat.clog 2 x
  have less : 2*b+3+1 < 2^b*2^3 := by
    have h : b < 2^b := Nat.lt_two_pow_self
    omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_pow_clog (b := 2) (by decide) x))
  change (2*b+3+1)*2^b < 2^(2*b+3)
  rw [Nat.pow_add,show (2:Nat)^(2*b) = 2^b*2^b by rw [two_mul b,Nat.pow_add]]
  exact (Nat.mul_lt_mul_of_pos_right less (by positivity : 0 < (2:Nat)^b)).trans_eq (by ac_rfl)

theorem enough (m q B W : Nat → Nat) (d z : Nat) (pos : 0 < B z) :
    trials m q (fun j ↦ Peel.groups m q B W d j+1) W d z * 2 <
      2 ^ Peel.passes m q B W d z := by
  let r := Peel.passes m q B W d z
  let c := m z+1+(q z+1)*W z
  have grow : (B z*r+1)*c + (z+1) ≤ (r+1)*(B z*c + (z+1)) := by
    have h : B z*r+1 ≤ (r+1)*B z := by rw [Nat.succ_mul, Nat.mul_comm r]; omega
    rw [Nat.mul_add (r+1) (B z*c) (z+1),← Nat.mul_assoc (r+1) (B z) c]
    exact Nat.add_le_add (Nat.mul_le_mul_right c h) (Nat.le_mul_of_pos_left _ (by omega))
  apply lt_of_le_of_lt _ (extra (trials m q B W d z * 2))
  change scale d z * ((B z*r+1)*c + (z+1))*2 ≤ (r+1)*(scale d z*(B z*c + (z+1))*2)
  exact (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left (scale d z) grow)).trans_eq (by ac_rfl)

theorem ready {m q B W k r t : Nat} {F : Feature m q W} {C : Peel.Action m}
    {xs : Set (Trace m)} (ok : Peel.Good F k B xs C) (pos : 0 < B)
    (enough : t*2 < 2^r) (p : 0 < B*r) :
    Ready (Peel.plan F C p) k t {v | Eligible q k xs v} :=
  fun Y hit ↦ ok.proper (Y := clean q k ∘ Joint.combine k Y)
    (fun _ ↦ screened (hit _ _)) pos enough p

variable {P : Nat → Suite} {bits m q N B W h : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (F : Fields bits m q N W) (C : Peel.Actions bits m q N) (B : Nat → Nat)

def task : Tasks.Task bits m q N :=
  fun z k u xs ↦ Peel.Good (F z k u) k (B z) xs (C z k u)

def Supported (err : Amount) : Prop :=
  Tasks.Supported J hh K e S f A (task F C B) err

def Full : Prop := Tasks.Full J hh K e f A (task F C B)

variable {J hh K e S f A F C B} {err : Amount}

theorem Full.supported (ok : Full J hh K e f A F C B) :
    Supported J hh K e S f A F C B (fun _ _ ↦ 0) :=
  Tasks.Full.supported ok

theorem Supported.attains (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (ok : Supported J hh K e S f A F C B err) (pos : ∀ z, 0 < B z) (d : Nat) :
    Attains J hh K e S f A (Peel.plans (Cap.fields F) (Peel.clipped C) pos d) d
      (Cap.amount q err) := by
  apply Tasks.Supported.attains lim ok
  intro z k u xs good
  exact ready (Peel.Good.shorten good) (pos z) (enough m q B W d z (pos z))
    (Peel.positive m q W pos d z)

variable (V : Peel.Meter.Software F C) (pos : ∀ z, 0 < B z)
    (pm : PolyBound m) (pq : PolyBound q) (pB : PolyBound B)
    (pW : PolyBound W) (ok : Peel.Meter.Fast V)

def base : FixedCoins.Algorithms Unit bits m q N :=
  Peel.Meter.directory V pos pm pq pB pW ok

def directory : FixedCoins.Algorithms Unit bits m q N :=
  Meter.wrap pm pq (base V pos pm pq pB pW ok)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem sameTraining (i : Unit) (d : Nat) :
    SameTraining ((directory V pos pm pq pB pW ok) i d).plan J P h := by
  apply Meter.of_stable (C := Peel.plans (Cap.fields F) (Peel.clipped C) pos d)
  · intro z k
    funext u
    simp only [Peel.plans,← Cap.stable F z k,← Peel.clipped_eq C z k]
  intro z k u a n X _
  rfl

theorem adequate (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (rare : UniformSmall (magnitude err)) (support : Supported J hh K e S f A F C B err) :
    Adequate (base V pos pm pq pB pW ok) J hh K e S f A :=
  fun d ↦ ⟨(),_,Cap.rare q rare,support.attains lim pos d⟩

theorem of_full (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (good : Full J hh K e f A F C B) :
    Adequate (base V pos pm pq pB pW ok) J hh K e S f A :=
  adequate V pos pm pq pB pW ok lim Teach.no_exceptions good.supported

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Rounds
