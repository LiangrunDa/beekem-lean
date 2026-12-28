module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDLimits
public import Proofs.BeeKEM.Security.PhaseTrafficScanFilteredSingle

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Traffic.Bands.Mirror (retained retained_initial retained_row)
open Traffic.ScanRows
open Neighborhood (Coord value)
open Pack.Labeling (permitted permitted_initial permitted_row)

abbrev Word (m q : Nat) := Coord m q → Bool
abbrev Catalog (m q : Nat) := Bool → Set (Word m q)

section Recorded

variable {m q k W N lo hi : Nat} {v t : Trace m} {F : Feature m q W}

def wallet (q k : Nat) (v : Trace m) : Word m q := value (retained q k v.log)

def demand (q lo hi : Nat) (v : Trace m) : Word m q :=
  value (Common.least q (Common.all m) {v with log := windowFrom lo hi 0 v.log})

theorem wallet_eq (F : Feature m q W) (k : Nat) (v : Trace m) :
    side F k false v = wallet q k v := by
  funext c
  apply Bool.eq_iff_iff.mpr
  change (!permitted k v c) = true ↔ value (retained q k v.log) c = true
  rw [Bool.not_eq_true',← Bool.not_eq_true]
  cases c with
  | inl x =>
    change _ ↔ (retained q k v.log).initial x = true
    rw [permitted_initial,retained_initial]
    push Not
    rfl
  | inr j =>
    change _ ↔ (retained q k v.log).row j = true
    rw [permitted_row,retained_row]
    push Not
    exact ⟨fun ⟨x,s,l,h,u,r⟩ ↦ ⟨x,u,s,l,h,r⟩,fun ⟨x,u,s,l,h,r⟩ ↦ ⟨x,s,l,h,u,r⟩⟩

theorem same_wallet (hit : Captures lo hi 0 k [] t v) : wallet q k v = wallet q k t := by
  have log : List.Forall₂ Weakens t.log v.log := by
    rw [hit.2.1]
    exact window_weakens _ _ _
  unfold wallet
  rw [Intervals.same_retention log]

theorem same_demand (hit : Captures lo hi 0 k [] t v) :
    side F k true v = demand q lo hi t := by
  change value (Common.least q (Common.all m) v) = _
  simp only [demand,Common.least,Common.liveRows,hit.1,hit.2.1]

def Covered (J : Partition (q+1) N) (k : Nat) (T : Catalog m q) (t : Trace m) : Prop :=
  ∀ i, wallet q k t ∈ T false ∨ demand q (J.left i) (J.right i) t ∈ T true

def admits (F : Feature m q W) (k : Nat) (T : Catalog m q) : Set (Trace m) :=
  {v | possible q k v = true ∧ (side F k true v ∈ T true ∨ side F k false v ∈ T false)}

theorem Covered.admits {J : Partition (q+1) N} {T : Catalog m q}
    (ok : Covered J k T t) (i : Fin N) (hit : Captures (J.left i) (J.right i) 0 k [] t v)
    (yes : possible q k v = true) : v ∈ admits F k T := by
  refine ⟨yes,?_⟩
  rw [wallet_eq,same_wallet hit,same_demand hit]
  exact (ok i).symm

variable {P : Suite} {n h : Nat}

theorem witnessed {D : Data (User m) (Draw P m q h) P n}
    {f : Transform (Draw P m q h) n} {A : Derived.Tagged P n m q}
    (J : Partition (q+1) N) (u : Seed n N (q+1)) (x : Draw P m q h) (y : Nat → Bits n)
    (b : Bool) :
    ∃ a, let i := (ticket n N (q+1) u).1
         Captures (J.left i) (J.right i) 0 k []
           (Pack.Block.ideal k D f A (x,a))
           (Joint.run k D f (fun w ↦ stage J k u (A w)) (x,y) b) := by
  let B := A (Derived.tags x)
  let input := ticket n N (q+1) u
  let j := input.1
  let p := truncate ((J.ord j).trans (J.le j)) input.2
  have hit := game_capture D f B k p b (J.ord j) (x,y)
  let w := switch (boundary (J.left j) (J.right j) b)
  obtain ⟨a,eq⟩ := Residual.realized D f (fun _ ↦ B) k x (attach p (x,y)).2 w
  refine ⟨a,?_⟩
  change Captures (J.left j) (J.right j) 0 k []
    (Public.visible ((D.derived f).game.run B k (fun _ ↦ false) (x,a))) _
  rw [← eq]
  exact hit

end Recorded

section Single

variable {m q k W N lo hi : Nat} {v t : Trace m} {F : Feature m q W}
    {T : Catalog m q}

theorem demand_single (short : hi-lo ≤ 1) {j : Wide.Slot q}
    (hit : Phase.target lo hi (Common.all m) t.log j) :
    demand q lo hi t = value (rosterLeast t.dag t.log j) := by
  let a : Trace m := {t with
    log := windowFrom lo hi 0 t.log
    guess := t.guess && (Cost.check t.dag 0 t.log).value}
  have track : Captures lo hi 0 0 [] t a := ⟨rfl,rfl,rfl⟩
  have eq := Intervals.same_least track short hit
  rw [← eq]
  rfl

theorem demand_empty (none : ¬∃ j : Wide.Slot q, Phase.target lo hi (Common.all m) t.log j) :
    demand q lo hi t = fun _ ↦ false := by
  let a : Trace m := {t with log := windowFrom lo hi 0 t.log}
  have miss : ¬∃ j : Wide.Slot q, Common.Targets (Common.all m) a.log j :=
    fun ⟨j,h⟩ ↦ none ⟨j,(Phase.target_iff ..).mpr h⟩
  unfold demand
  rw [Common.least_of_empty (t := a) miss]
  funext c
  cases c <;> rfl

theorem from_single {J : Partition (q+1) N} (short : Selective.Tiny J)
    (empty : (fun _ ↦ false) ∈ T true)
    (ok : ∀ j : Wide.Slot q, Common.Targets (Common.all m) t.log j →
      wallet q k t ∈ T false ∨ value (rosterLeast t.dag t.log j) ∈ T true) :
    Covered J k T t := by
  intro i
  by_cases h : ∃ j : Wide.Slot q, Phase.target (J.left i) (J.right i) (Common.all m) t.log j
  · obtain ⟨j,hit⟩ := h
    rw [demand_single (short i) hit]
    exact ok _ hit.original
  right
  rw [demand_empty h]
  exact empty

end Single

section Classes

variable {m q W B d : Nat} {T : Catalog m q}

def Small (T : Catalog m q) (B : Nat) :=
  ∀ b, History (fun _ ↦ True) id (T b) B

def Low (T : Catalog m q) (d : Nat) :=
  ∀ b, Dimension (fun _ ↦ True) id (T b) d

theorem Small.profiles (ok : Small T B) (F : Feature m q W) (k : Nat) :
    Profiles F k B (admits F k T) := by
  refine ⟨fun _ h ↦ h.1,fun b v ↦ side F k b v ∈ T b,fun _ h ↦ h.2,?_⟩
  intro b
  obtain ⟨name,eq⟩ := ok b
  exact ⟨fun v ↦ name (side F k b v),fun _ h _ g same c _ ↦ eq _ h.2 _ g.2 same c trivial⟩

theorem Low.limited (ok : Low T d) (F : Feature m q W) (k : Nat) :
    Limited F k d (admits F k T) := by
  refine ⟨fun _ h ↦ h.1,fun b v ↦ side F k b v ∈ T b,fun _ h ↦ h.2,?_⟩
  intro b S indep
  apply ok b S
  refine ⟨fun _ _ ↦ trivial,?_⟩
  intro u sub
  obtain ⟨v,h,eq⟩ := indep.2 u sub
  exact ⟨_,h.2,eq⟩

end Classes

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
