module

public import Proofs.BeeKEM.Security.PhaseCostScore
public import Proofs.BeeKEM.Security.PhaseLearningPruneExact
public import Proofs.BeeKEM.Security.PhaseLearningPruneDiagonal
public import Proofs.BeeKEM.Security.GeneralWalletCritical
public import Proofs.BeeKEM.Security.PhaseLearningColorSpread

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Cap

open IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Keyed (Policy)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

variable {P : Suite} {m q h n N Q W t w r u : Nat}

theorem stage_eq {U : Type} [DecidableEq U] (J : Partition Q N) (k : Nat)
    (d : Seed n N Q) {A : Phase.Player U P n} (lim : Game.QueryBound A Q) :
    Phase.stage J k d A = Phase.stage J (cap Q k) d A :=
  player_cap k _ _ lim

theorem run_eq (J : Partition (q+1) N) (k : Nat) (d : Seed n N (q+1))
    (G : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    {A : Derived.Tagged P n m q} (lim : ∀ a, Game.QueryBound (A a) (q+1)) :
    Joint.run k G f (fun a ↦ Phase.stage J k d (A a)) =
      Joint.run (cap (q+1) k) G f (fun a ↦ Phase.stage J (cap (q+1) k) d (A a)) := by
  funext ω b
  unfold Joint.run
  rw [(capped G f (stage_limit k J d (lim _))).same,stage_eq J k d (lim _)]

theorem run_length (J : Partition (q+1) N) (k : Nat) (d : Seed n N (q+1))
    (G : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    {A : Derived.Tagged P n m q} (lim : ∀ a, Game.QueryBound (A a) (q+1))
    (ω : Coins (Draw P m q h) (Bits n)) (b : Bool) :
    (Joint.run k G f (fun a ↦ Phase.stage J k d (A a)) ω b).log.length ≤ q+1 :=
  (stage_limit k J d (lim (Derived.tags ω.1))).length (G.derived f).game k (fun _ ↦ b) ω

theorem verdict_eq (k : Nat) {v : Trace m} (len : v.log.length ≤ Q) :
    verdict k v = verdict (cap Q k) v := by
  unfold verdict
  rw [check_cap v.dag k len]

theorem screen_eq (k : Nat) {v : Trace m} (len : v.log.length ≤ Q) :
    Joint.screen k v = Joint.screen (cap Q k) v := by
  unfold Joint.screen
  rw [verdict_eq k len]

theorem combine_eq (k : Nat) {Y : Fin t → Pair m} (len : ∀ i b, (Y i b).log.length ≤ Q) :
    Joint.combine k Y = Joint.combine (cap Q k) Y := by
  funext a
  exact screen_eq k (len _ _)

theorem combine_length (k : Nat) {Y : Fin t → Pair m} (len : ∀ i b, (Y i b).log.length ≤ Q)
    (a : Fin (t*2)) : (Joint.combine k Y a).log.length ≤ Q := by
  simp only [Joint.combine, Joint.screen]
  split
  · exact len _ _
  exact Nat.zero_le _

theorem permitted_eq (k : Nat) {v : Trace m} (len : v.log.length ≤ Q) :
    Labeling.permitted (q := q) k v = Labeling.permitted (cap Q k) v := by
  have rows (s : View) (x : User m) (i : Nat) :
      k ≤ Scan.issuedAfter v.log s x i ↔ cap Q k ≤ Scan.issuedAfter v.log s x i := by
    have h : Scan.issuedAfter v.log s x i ≤ Q := Scan.issuedAfter_bound.trans len
    unfold cap
    omega
  have initial (s : View) (x : User m) (i : Nat) :
      k ≤ Scan.later v.log s x i ↔ cap Q k ≤ Scan.later v.log s x i := by
    have h : Scan.later v.log s x i ≤ Q := Scan.later_le.trans (Scan.issuedAfter_bound.trans len)
    unfold cap
    omega
  funext c
  apply Bool.eq_iff_iff.mpr
  cases c with
  | inl _ => simp only [Labeling.permitted_initial,initial]
  | inr _ => simp only [Labeling.permitted_row,rows]

theorem wallet_iff (k : Nat) (M : Mask m q) {v : Trace m} (len : v.log.length ≤ Q) :
    M.OutsideWallet v.log k ↔ M.OutsideWallet v.log (cap Q k) := by
  simp only [Labeling.wallet_iff_permitted,permitted_eq k len]

theorem clash_eq (F : Feature m q W) (k : Nat) {x : Trace m} (y : Trace m)
    (len : x.log.length ≤ Q) (a : Coord m q) :
    clash F k x y a = clash F (cap Q k) x y a := by
  simp only [clash,Labeling.Limits.high,Joint.limits,permitted_eq k len]
  rfl

theorem edge_eq (F : Feature m q W) (k : Nat) {x y : Trace m}
    (hx : x.log.length ≤ Q) (hy : y.log.length ≤ Q) :
    edge F k x y = edge F (cap Q k) x y := by
  simp only [edge,clash_eq F k y hx,clash_eq F k x hy]

theorem label_eq (F : Feature m q W) (k : Nat) (r : Nat) (pos : 0 < u)
    {v : Fin t → Trace m} (len : ∀ a, (v a).log.length ≤ Q) :
    (Many.Exact.plan (rule F) r u pos).label k t v =
      (Many.Exact.plan (rule F) r u pos).label (cap Q k) t v :=
  congrArg (Many.Exact.color r u pos t) (funext fun a ↦ funext fun b ↦ edge_eq F k (len a) (len b))

theorem data_eq (F : Feature m q W) (k : Nat) (r : Nat) (pos : 0 < u)
    {Y : Fin t → Pair m} (len : ∀ i b, (Y i b).log.length ≤ Q) :
    data (Many.Exact.plan (rule F) r u pos) k Y =
      data (Many.Exact.plan (rule F) r u pos) (cap Q k) Y := by
  simp only [data,label_eq F k r pos (combine_length (cap Q k) len),combine_eq k len]

theorem code_eq (F : Feature m q W) (k : Nat) (r : Nat) (pos : 0 < u)
    {Y : Fin t → Pair m} (len : ∀ i b, (Y i b).log.length ≤ Q) :
    Prune.code (Many.Exact.plan (rule F) r u pos) k Y =
      Prune.code (Many.Exact.plan (rule F) r u pos) (cap Q k) Y := by
  unfold Prune.code
  rw [data_eq F k r pos len]

theorem learn_eq (F : Feature m q W) (k : Nat) (r : Nat) (pos : 0 < u)
    {Y : Fin t → Pair m} (len : ∀ i b, (Y i b).log.length ≤ Q) :
    Prune.learn P h (Many.Exact.plan (rule F) r u pos) k Y =
      Prune.learn P h (Many.Exact.plan (rule F) r u pos) (cap Q k) Y := by
  unfold Prune.learn
  rw [data_eq F k r pos len]

theorem train_eq (F : Feature m q W) (k : Nat) (r : Nat) (pos : 0 < u)
    {Y : Fin w → Pair m} (len : ∀ i b, (Y i b).log.length ≤ Q) (pw : 0 < w) (t i : Nat) :
    Prune.train (P := P) (h := h) k (Many.Exact.plan (rule F) r u pos) Y pw t i =
      Prune.train (cap Q k) (Many.Exact.plan (rule F) r u pos) Y pw t i :=
  learn_eq F k r pos (Y := fun j ↦ Y (select pw t i j)) (fun _ b ↦ len _ b)

section Family

variable {P : Nat → Suite} {bits m q N W h w : Nat → Nat}
    (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    {A : Derived.Actors P bits m q} (X : Drawers P m q h w)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))

include lim

theorem records_eq (z k : Nat) :
    Joint.records J hh K e f A X z k =
      Joint.records J hh K e f A X z (cap (q z+1) k) := by
  funext d i
  exact congrFun (run_eq (J z) k d (generate (m z) (q z) (h z) (hh z) (K z) (e z))
    (f z) (lim z)) _

theorem records_length (z k : Nat) (d : Seeds bits q N z) (i : Fin (widthOf bits q w z))
    (b : Bool) : (Joint.records J hh K e f A X z k d i b).log.length ≤ q z+1 :=
  run_length (J z) k d (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (lim z) _ b

theorem fit_eq {F : Fields bits m q N W} (stable : ∀ z k, F z k = F z (cap (q z+1) k))
    (r d : Nat) (pw : ∀ z, 0 < w z) (t : Nat → Nat) (i z k : Nat) :
    Prune.fit P h (Exact.plans F r d) (Joint.records J hh K e f A X)
        (width_pos bits q pw) t i z k =
      Prune.fit P h (Exact.plans F r d) (Joint.records J hh K e f A X)
        (width_pos bits q pw) t i z (cap (q z+1) k) := by
  funext a
  simp only [Prune.fit, Exact.plans, Many.Exact.plans, Many.Meter.rules,
    ← stable z k, ← records_eq J hh K e f X lim z k]
  exact train_eq (F z k a) k r (Many.limit_pos m q W (r+1) d z)
    (records_length J hh K e f X lim z k a) _ _ _

end Family

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Cap
