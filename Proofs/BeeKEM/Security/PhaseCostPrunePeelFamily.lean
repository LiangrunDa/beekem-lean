module

public import Proofs.BeeKEM.Security.PhaseCostPrunePeel
public import Proofs.BeeKEM.Security.OracleRandomBitsCapPrune

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Meter

open IdealSecret SingleChallenge
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Labeling (Limits Site Buckets)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

open MeasureTheory
open Batch.Path (Sources)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

theorem train_eq {P : Suite} {m q W B h Q w : Nat} (F : Feature m q W)
    (C : Action m) (p : 0 < B) (k : Nat) {Y : Fin w → Pair m}
    (len : ∀ i b, (Y i b).log.length ≤ Q) (pw : 0 < w) (t i : Nat) :
    Prune.train (P := P) (h := h) k (plan F C p) Y pw t i =
      Prune.train (cap Q k) (plan F C p) Y pw t i := by
  let U := fun j ↦ Y (select pw t i j)
  have same := Cap.combine_eq k (Y := U) (fun _ b ↦ len _ b)
  simp only [Prune.train,Prune.learn,data,plan,show Joint.combine k (fun j ↦ Y (select pw t i j)) =
    Joint.combine (cap Q k) (fun j ↦ Y (select pw t i j)) from same]

variable {P : Nat → Suite} {bits m q N W h B : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {F : Fields bits m q N W}
    {C : Actions bits m q N} {err : Amount}

theorem training (F : Fields bits m q N W) (C : Actions bits m q N)
    (pos : ∀ z, 0 < B z) (d : Nat) :
    SameTraining (plans (Cap.fields F) (clipped C) pos d) J P h := by
  intro w hh K e f A X lim pw t i z k
  funext u
  simp only [Prune.fit,plans,Oracle.RandomBits.clipped,← Cap.stable F z k,
    ← clipped_eq C z k, ← Cap.records_eq J hh K e f X lim z k]
  exact train_eq (Cap.fields F z k u) (clipped C z k u) (positive m q W pos d z) k
    (Cap.records_length J hh K e f X lim z k u) _ _ _

variable (V : Software F C) (pos : ∀ z, 0 < B z) (pm : PolyBound m) (pq : PolyBound q)
    (pB : PolyBound B) (pW : PolyBound W) (ok : Fast V)

theorem sameTraining (i : Unit) (d : Nat) :
    SameTraining ((directory V pos pm pq pB pW ok) i d).plan J P h :=
  training F C pos d

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

theorem adequate (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (rare : UniformSmall (magnitude err)) (support : Peel.Supported J hh K e f A F C S B err) :
    FixedCoins.Adequate (directory V pos pm pq pB pW ok) J hh K e S f A :=
  fun d ↦ ⟨(),_,Cap.rare q rare,(support.cap lim).attains pos d⟩

theorem of_full (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (support : Peel.Full J hh K e f A F C B) :
    FixedCoins.Adequate (directory V pos pm pq pB pW ok) J hh K e S f A :=
  adequate V pos pm pq pB pW ok lim ⟨_,Negligible.zero,fun _ _ _ ↦ by simp [magnitude]⟩
    support.supported

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Meter
