module

public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerSecure
public import Proofs.BeeKEM.Security.PhaseCostPruneUnarySecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Roster

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open SingleChallenge
open HeldOut (Trace)
open Polar.Stagger (Local Routes field fields programs)
open LocalCycles (Row Reached base history)
open Phase.Auto (Cuts)
open Lottery (RawPolicy FlexPolicy)
open Lottery.Audit (RawClass FlexClass)
open Varying (height)
open Oracle

variable {m q k n lo hi : Nat} {x y : Trace m} {U Ω : Type} {P : Suite}

private theorem adds_delivery (a : U) (c : Nat) (xs : List U) :
    addCount (Growing.deliveries a c xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change addCount (.deliver a c b :: Growing.deliveries a c xs) = 0
    simpa only [addCount,List.countP_cons,Query.isAdd,Bool.false_eq_true,↓reduceIte,Nat.add_zero] using ih

private theorem adds_initial (a b : U) (xs : List U) :
    addCount (Growing.setupLog a b xs) = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    rw [Growing.setupLog,addCount,List.countP_append,Growing.addedLog,
      List.countP_cons,Query.isAdd]
    change addCount (Growing.setupLog a b us) + (addCount (Growing.deliveries _ _ _) + 1) = _
    rw [ih,adds_delivery,List.length_cons]

private theorem adds_turns (a : U) (e r : Nat) : addCount (Growing.turns a e r) = 0 := by
  induction r generalizing e with
  | zero => rfl
  | succ r ih =>
    rw [Growing.turns]
    simpa only [addCount,List.countP_cons,Query.isAdd,Bool.false_eq_true,↓reduceIte,Nat.add_zero] using ih (e+1)

private theorem adds_records (r : Nat) (rows : List (Row U)) :
    addCount (LocalCycles.records r rows) = 0 := by
  induction rows with
  | nil => rfl
  | cons b bs ih =>
    change addCount (b.entries r ++ LocalCycles.records r bs) = 0
    rw [Row.entries,addCount,List.countP_append,List.countP_append]
    change addCount (Growing.turns b.who b.op r) + 0 + addCount (LocalCycles.records r bs) = 0
    rw [adds_turns,ih]

theorem adds_history (a b : U) (xs : List U) (r : Nat) (rows : List (Row U)) :
    addCount (history a b xs r rows) = xs.length + 1 := by
  rw [history,LocalCycles.startLog,addCount,List.countP_append,List.countP_append,
    List.countP_append]
  change addCount (Growing.setupLog a b xs) + 0 +
    addCount (Growing.deliveries a _ (b :: xs)) + addCount (LocalCycles.records r rows) = _
  rw [adds_initial,adds_delivery,adds_records]

theorem adds_window (lo hi : Nat) (qs : List (Query U)) :
    addCount (window lo hi qs) = addCount qs := by
  have same := window_weakens lo hi qs
  generalize window lo hi qs = ys at same ⊢
  induction same with
  | nil => rfl
  | cons h _ ih =>
    unfold addCount at ih ⊢
    cases h <;> simp [List.countP_cons,Query.isAdd,ih]

def bucket (x : Trace m) : Nat := addCount x.log - 1

structure Scored (q k : Nat) (x : Trace m) : Prop where
  small : bucket x < m
  localAt : Local q k (bucket x + 4) x

theorem Scored.hide (ok : Scored q k x) (cap : Captures lo hi 0 k [] x y) : Scored q k y := by
  have eq : bucket y = bucket x := by rw [bucket,bucket,cap.2.1,←window,adds_window]
  exact ⟨eq.symm ▸ ok.small,by rw [eq]; exact ok.localAt.hide cap⟩

theorem Scored.visible (ok : Scored q k x) : Scored q k (Public.visible x) :=
  ⟨ok.small,ok.localAt.visible⟩

theorem scored {A : Wide.Player P n m} (ok : Routes A) (D : Data (User m) Ω P n)
    (f : Transform Ω n) (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n))
    (win : Game.Accept k true ((D.derived f).game.run A k w ω)) :
    Scored q k ((D.derived f).game.run A k w ω) := by
  obtain ⟨_,C,rs,_,log,track⟩ := ok.reached D f k w ω
  have order := Pack.serial_derived D f A k w ω
  have real := Timing.actual_derived D k ω w A f
  have key := track.permitted
  rw [←log] at key
  have valid := (key.trace order (Opening.chronology D f A k w ω) real).valid
    (q := q) (use := Common.all m) order real win.1
  have eq : bucket ((D.derived f).game.run A k w ω) = C.guests.length := by
    rw [bucket,log,adds_history,Nat.add_sub_cancel]
  have size : C.guests.length + 2 ≤ m + 1 := by
    simpa only [List.length_cons,User,Fintype.card_fin] using C.good.length_le_card
  exact ⟨by omega,by rw [eq]; exact valid⟩

theorem Scored.separate (left : Scored q k x) (right : Scored q k y)
    (clash : edge (field m q) k x y = true) : bucket x ≠ bucket y := by
  obtain ⟨t,_,hit⟩ := List.any_eq_true.mp clash
  rcases Bool.or_eq_true_iff.mp hit with h | h
  · obtain ⟨_,_,lt,le,_⟩ := Polar.Stagger.gap (j := t) right.localAt left.localAt h
    omega
  obtain ⟨_,_,lt,le,_⟩ := Polar.Stagger.gap (j := t) left.localAt right.localAt h
  omega

theorem feasible {pool : Set (Trace m)} {B : Nat}
    (size : m ≤ B) (scores : ∀ x ∈ pool, Scored q k x) :
    Feasible (field m q) k B pool := by
  refine feasible_iff.mpr ⟨fun x : pool ↦ ⟨bucket x.val,lt_of_lt_of_le (scores x.val x.property).small size⟩,?_⟩
  exact fun x y hit eq ↦ (scores x x.2).separate (scores y y.2) hit (congrArg Fin.val eq)

section

variable {P : Nat → Suite} {bits m q h N B : Nat → Nat} {J : Cuts q N}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

theorem full_of_scored (ok : ∀ z k, 1 ≤ k → ∀ tag w ω,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let x := (D.derived (f z)).game.run (A z tag) k w ω
    Game.Accept k true x → Scored (q z) k x)
    (size : ∀ z, m z ≤ B z) :
    Full J hh K e f A (fields bits m q N) B := by
  intro z k hk u
  apply feasible (size z)
  rintro _ ⟨win,ω,b,rfl⟩
  let i := (ticket (bits z) (N z) (q z+1) u).1
  let p := truncate (((J z).ord i).trans ((J z).le i)) (ticket (bits z) (N z) (q z+1) u).2
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  have cap := game_capture D (f z) (A z (Derived.tags ω.1)) k p b ((J z).ord i) ω
  exact ((ok z k hk _ _ _ (cap.score.mp win)).hide cap).visible

theorem full (ok : ∀ z tag, Routes (A z tag)) (size : ∀ z, m z ≤ B z) :
    Full J hh K e f A (fields bits m q N) B :=
  full_of_scored (fun z k _ tag w ω ↦ scored (ok z tag) _ (f z) k w ω) size

end

section

variable {P : Nat → Suite} {bits q h N : Nat → Nat} {J : Cuts q N}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) m (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits (fun _ ↦ m) q}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

theorem bounded (ok : ∀ z tag, Routes (A z tag)) :
    FixedCoins.Bounded J hh K e S f A (fields bits (fun _ ↦ m) q N) :=
  ⟨m-2,_,Teach.no_exceptions,(full (B := fun _ ↦ m-2+2) ok (fun _ ↦ by omega)).supported⟩

end

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Roster
