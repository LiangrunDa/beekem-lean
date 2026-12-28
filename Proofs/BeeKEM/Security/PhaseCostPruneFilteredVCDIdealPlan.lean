module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDSupport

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

open Ordinary (Pairs Flags observation)
open Neighborhood (Coord)

section Palettes

variable {m q k W B n : Nat} {F : Feature m q W} {xs : Set (Trace m)}
    {x y : Trace m}

theorem opposition (yes : Clear q k xs) (hx : x ∈ xs) (hy : y ∈ xs) (b : Bool)
    {c : Coord m q} (conflict : clash F k x y c = true) :
    side F k b x c ≠ side F k b y c := by
  have left := yes.low (F := F) hx c
  have right := yes.low (F := F) hy c
  simp only [clash,Bool.and_eq_true,Bool.not_eq_true'] at conflict
  cases b
  · simp [side,conflict.2,right conflict.1.1]
  have off : (Joint.limits F k x).low c ≠ true := fun h ↦
    Bool.noConfusion ((left h).symm.trans conflict.2)
  simpa [side,conflict.1.1] using off

theorem differ (yes : Clear q k xs) (hx : x ∈ xs) (hy : y ∈ xs) (b : Bool)
    (conflict : edge F k x y = true) :
    ¬∀ c, relevant F k xs c → side F k b x c = side F k b y c := by
  intro agree
  obtain ⟨c,_,both⟩ := List.any_eq_true.mp conflict
  rcases (Bool.or_eq_true ..).mp both with h|h
  · exact opposition yes hx hy b h (agree c ⟨x,hx,y,hy,h⟩)
  exact opposition yes hy hx b h (agree c ⟨y,hy,x,hx,h⟩).symm

theorem feasible (ok : Profiles F k B xs) : Feasible F k (B+B) xs := by
  classical
  obtain ⟨yes,R,all,hist⟩ := ok
  choose name law using hist
  let branch : xs → Bool := fun x ↦ decide (R true x.val)
  have mem (x : xs) : R (branch x) x.val := by
    by_cases test : R true x.val
    · simp [branch,test]
    simpa [branch,test] using (all _ x.2).resolve_left test
  let key := fun x : xs ↦ (branch x,name (branch x) x.val)
  let pair : Bool × Fin B ≃ Fin (B+B) :=
    Fintype.equivFinOfCardEq (by simp [two_mul])
  apply feasible_iff.mpr
  refine ⟨fun x ↦ pair (key x),fun x y hit eq ↦ ?_⟩
  obtain ⟨hb,hn⟩ := Prod.mk.inj (pair.injective eq)
  rw [← hb] at hn
  exact differ yes x.2 y.2 (branch x) hit
    (law _ _ ⟨x.2,mem x⟩ _ ⟨y.2,by rw [hb]; exact mem y⟩ hn)

def groups (B : Nat) := (B+1)+(B+1)

theorem positive (B : Nat) : 0 < groups B := by unfold groups; omega

theorem of_sparse (yes : Clear q k xs) (ok : sparse F k xs B) :
    Feasible F k (groups B) xs :=
  feasible (to_profiles ok yes)

def pool (Y : Fin n → Joint.Pair m) (E : Fin n → Bool) : Set (Trace m) :=
  {v | ∃ i, E i = false ∧ Y i false = v}

end Palettes

variable {bits m q w B : Nat → Nat}

def Paint (m q B : Nat → Nat) (Y : Pairs bits m q w) : Prop :=
  ∃ E : Flags bits q w, Risk.SmallCount q E ∧
    ∀ z k, 1 ≤ k → k ≤ q z+2 →
      Feasible (observation (m z) (q z)) k (B z) (pool (Y z k) (E z k))

theorem paint_iff {Y : Pairs bits m q w} :
    Paint m q B Y ↔ ∃ E : Flags bits q w, Risk.SmallCount q E ∧
      ∀ z k, 1 ≤ k → k ≤ q z+2 →
        ∃ d : pool (Y z k) (E z k) → Fin (B z),
          ∀ a b, edge (observation (m z) (q z)) k a.val b.val = true → d a ≠ d b := by
  simp only [Paint,feasible_iff]

def Width (m q B : Nat → Nat) (Y : Pairs bits m q w) : Prop :=
  ∃ E : Flags bits q w, Risk.SmallCount q E ∧
    ∀ z k, 1 ≤ k → k ≤ q z+2 →
      Clear (q z) k (pool (Y z k) (E z k)) ∧
      sparse (observation (m z) (q z)) k (pool (Y z k) (E z k)) (B z)

theorem Width.paint {Y : Pairs bits m q w} (ok : Width m q B Y) :
    Paint m q (fun z ↦ groups (B z)) Y := by
  obtain ⟨E,rare,good⟩ := ok
  exact ⟨E,rare,fun z k hk up ↦ of_sparse (good z k hk up).1 (good z k hk up).2⟩

theorem groups_poly (pB : PolyBound B) : PolyBound (fun z ↦ groups (B z)) :=
  let t := pB.add (PolyBound.const 1)
  t.add t

abbrev Pages (m q B : Nat → Nat) :=
  ∀ z, Fin (q z+3) → Bits (Teach.capacity (m z) (q z) (B z) 1)

def index (Q k : Nat) : Fin (Q+3) := ⟨cap (Q+1) k, Nat.lt_succ_of_le (cap_le _ _)⟩

def get (a : Pages m q B) (z k : Nat) : Code (m z) (q z) (B z) 1 :=
  fun c ↦ a z (index (q z) k) (Advice.address _ _ _ _ c)

def Covers (Y : Pairs bits m q w) (a : Pages m q B) (E : Flags bits q w) : Prop :=
  ∀ z k, 1 ≤ k →
    ∀ x ∈ pool (Y z (cap (q z+1) k)) (E z (cap (q z+1) k)),
      ∃ i, Between (observation (m z) (q z)) (cap (q z+1) k) (decode (get a z k)) i x

theorem Paint.choose {Y : Pairs bits m q w} (ok : Paint m q B Y) :
    ∃ (a : Pages m q B) (E : Flags bits q w), Risk.SmallCount q E ∧ Covers Y a E := by
  classical
  obtain ⟨E,rare,works⟩ := ok
  have one (z) (j : Fin (q z+3)) : ∃ D : Pack.Online (m z) (q z) (B z),
      1 ≤ j.val → ∀ x ∈ pool (Y z j.val) (E z j.val),
        ∃ i, Between (observation (m z) (q z)) j.val D i x := by
    by_cases lo : 1 ≤ j.val
    · obtain ⟨D,all⟩ := works z j.val lo (Nat.le_of_lt_succ j.isLt)
      exact ⟨D,fun _ ↦ all⟩
    exact ⟨⟨fun _ _ ↦ false,fun _ _ _ ↦ false⟩,fun h ↦ False.elim (lo h)⟩
  choose D persist using one
  let pages : Pages m q B :=
    fun z j r ↦ encode 1 (D z j) ((Advice.address _ _ _ _).symm r)
  refine ⟨pages,E,rare,?_⟩
  intro z k lo x hx
  have lookup : get pages z k = encode 1 (D z (index (q z) k)) := by
    funext c
    simp only [get,pages,Equiv.symm_apply_apply]
  rw [lookup]
  exact (persist z (index (q z) k) (cap_pos _ lo) _ hx).imp
    fun i hit ↦ (Prune.between_iff _).mpr hit

def space (m q B : Nat → Nat) := fun z ↦ (q z+3)*Teach.capacity (m z) (q z) (B z) 1

theorem space_poly (pm : PolyBound m) (pq : PolyBound q) (pB : PolyBound B) :
    PolyBound (space m q B) :=
  (pq.add (PolyBound.const 3)).mul (Teach.capacity_poly pm pq pB (PolyBound.const 1))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Ideal
