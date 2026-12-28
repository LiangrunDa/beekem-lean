module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsChronoGuard

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Chrono

open IdealSecret SingleChallenge Wide Wide.Select Wide.Select.Timing
open Wide.Select.Common.Pack
open Neighborhood (Coord value)
open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune

variable {m q k d W n L : Nat} {i j a b : Wide.Slot q} {x : User m}
    {s : View} {t v : Trace m} {c : Coord m q}

open Phase.Private (Original Tagged rawPlayer flexPlayer)
open Phase.Private.Single (Once RawOnce FlexOnce)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

def enlarge (p : Spans m q d) (w : Nat) : Spans m q w :=
  fun i ↦ if h : i.val < d then p ⟨i.val,h⟩ else (0,0)

theorem marked_enlarge (p : Spans m q d) (le : d ≤ W) :
    marked (enlarge p W) c = marked p c := by
  apply Bool.eq_iff_iff.mpr
  rw [marked_iff,marked_iff]
  constructor
  · rintro ⟨i,yes⟩
    by_cases small : i.val < d
    · rw [enlarge,dite_eq_left small] at yes
      exact ⟨_,yes⟩
    rw [enlarge,dite_eq_right small] at yes
    exact ((address_pos c).not_ge yes.2).elim
  rintro ⟨i,yes⟩
  refine ⟨⟨i.val,i.isLt.trans_le le⟩,?_⟩
  rw [enlarge,dite_eq_left i.isLt]
  exact yes

theorem Fits.increase (h : Fits d q k t) (le : d ≤ W) : Fits W q k t := by
  obtain ⟨mode,p,yes⟩ := h
  refine ⟨mode,enlarge p W,?_⟩
  have eq : test mode (enlarge p W) = test mode p := by
    funext c
    simp only [test,marked_enlarge _ le]
  rw [eq]
  exact yes

def Recover (t : Trace m) (i : Wide.Slot q) : Prop :=
  ∃ l r lo, Sweep t (skip m l r) lo i ∧ Guarded t (skip m l r) lo (i.val+1)

theorem Recover.of_current {lo l r : Nat} (start : lo ≤ i.val+1)
    (recent : ∀ b, Relevant t i b → lo ≤ b.val+1 → Current t (skip m l r) lo b)
    (ok : Guarded t (skip m l r) lo (i.val+1)) : Recover t i :=
  ⟨l,r,lo,⟨start,fun b scope low ↦ (recent b scope low).recent⟩,ok⟩

theorem Recover.of_delivery (hit : Common.Targets (Common.all m) t.log i)
    (done : ∀ x s, Query.compromise x s ∈ t.log → i.val+1 ∈ s ∧ Initial t x s) :
    Recover t i := by
  apply of_current (l := 1) (r := 0) (lo := 0) (Nat.zero_le _)
  · intro b _ _ x _
    refine ⟨.inl (decide_eq_true ?_),fun j _ _ lt ↦ (Nat.not_lt_zero j lt).elim⟩
    omega
  intro x s leak
  exact Guard.of_seen hit (done x s leak).1 (fun _ ↦ (done x s leak).2)

theorem recover (log : Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (one : challengeCount t.log ≤ 1)
    (ok : ∀ i : Wide.Slot q, Common.Targets (Common.all m) t.log i → Recover t i) :
    Fits 3 q k t := by
  classical
  by_cases any : ∃ i : Wide.Slot q, Common.Targets (Common.all m) t.log i
  · obtain ⟨i,hit⟩ := any
    obtain ⟨_,_,_,sweep,guard⟩ := ok i hit
    exact recovery log safe (Opened.once one hit sweep) guard
  exact (empty (q := q) (t := t) fun i hit ↦ any ⟨i,hit⟩).increase (by decide)

theorem actual {P : Suite} {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n m) (d : Nat)
    (one : Once A)
    (ok : let v := Phase.Private.Window.Last.front d (Public.visible ((D.derived f).game.run A k w ω))
          ∀ i : Wide.Slot q, Common.Targets (Common.all m) v.log i → Recover v i) :
    Fits 3 q d (Phase.Private.Window.Last.front d (Public.visible ((D.derived f).game.run A k w ω))) :=
  recover (Cross.actual D f k ω w A d).toEntryLog.toActual
    (Phase.Private.Window.Last.front_safe _ _) (one.front (D.derived f).game k w ω d) ok

section Series

open Phase
open Cross.Projection (histories history_log)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {A : Original P bits m σ r} {T : Tagged P bits m q σ r}
    {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Nat → Derived.Actors P bits m q}

def Recovery (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (X : Nat → Derived.Actors P bits m q) : Prop :=
  ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
    ∀ t ∈ histories hh S f X j.val z a, ∀ i : Wide.Slot (q z),
      Common.Targets (Common.all (m z)) t.log i → Recover t i

theorem Recovery.all (ok : Recovery hh S f r X)
    (one : ∀ j z tags, Once (X j z tags)) : (book m q 3).All hh S f r X := by
  apply (all_iff hh S f X 3).mpr
  intro z a lo hi j t ht
  obtain ⟨log,safe⟩ := history_log hh S f X j.val z a t ht
  apply recover log.toActual safe _ (ok z a lo hi j t ht)
  obtain ⟨ω,rfl⟩ := ht
  exact (one j.val z (Derived.tags ω.1)).front
    ((Private.protocol S hh m q z).derived (f z)).game a (fun _ ↦ false) ω a

theorem Recovery.raw (one : RawOnce q A)
    (ok : Recovery hh S f r (fun j z _ ↦ rawPlayer q A j z)) :
    (book m q 3).All hh S f r (fun j z _ ↦ rawPlayer q A j z) :=
  ok.all (fun j z _ ↦ one z j)

theorem Recovery.flex (one : FlexOnce T) (ok : Recovery hh S f r (flexPlayer T)) :
    (book m q 3).All hh S f r (flexPlayer T) :=
  ok.all (fun j z tags ↦ one z j tags)

end Series

end Observe.Windows.Chrono

end Proofs.BeeKEM.Security.Live.Agreement
