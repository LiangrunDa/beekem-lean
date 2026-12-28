module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPanelPrivate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

section Matching

variable {n B : Nat} {α : Type} {v : Bool → Fin n → α}
    {hit : Fin n → Fin n → Bool}

def sweep (hit : Fin n → Fin n → Bool) : List (Fin n) → List (Fin n)
  | [] => []
  | i::is =>
    let tail := sweep hit is
    if tail.any (hit i) then tail else i :: tail

theorem shorter (hit : Fin n → Fin n → Bool) (xs : List (Fin n)) :
    (sweep hit xs).length ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons i is ih =>
    simp only [sweep]
    split <;> simp only [List.length_cons] <;> omega

def Compares (v : Bool → Fin n → α) (hit : Fin n → Fin n → Bool) : Prop :=
  ∀ i j, hit i j = true ↔ ∃ b, v b i = v b j

theorem Compares.independent (ok : Compares v hit) (xs : List (Fin n)) :
    (sweep hit xs).Nodup ∧ ∀ b, Set.InjOn (v b) (sweep hit xs).toFinset := by
  induction xs with
  | nil => simp [sweep]
  | cons i is ih =>
    simp only [sweep]
    split
    · exact ih
    rename_i free
    have diff (b) (j) (mem : j ∈ sweep hit is) : v b i ≠ v b j :=
      fun eq ↦ free (List.any_eq_true.mpr ⟨j,mem,(ok _ _).mpr ⟨b,eq⟩⟩)
    refine ⟨List.nodup_cons.mpr ⟨fun h ↦ diff false _ h rfl,ih.1⟩,?_⟩
    intro b u hu w hw eq
    simp only [Finset.mem_coe,List.mem_toFinset,List.mem_cons] at hu hw
    rcases hu with rfl|hu <;> rcases hw with rfl|hw
    · rfl
    · exact (diff b _ hw eq).elim
    · exact (diff b _ hu eq.symm).elim
    exact ih.2 b (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr hw) eq

theorem Compares.maximal (ok : Compares v hit) (xs : List (Fin n))
    (i : Fin n) (hi : i ∈ xs) : ∃ j ∈ sweep hit xs, ∃ b, v b i = v b j := by
  induction xs with
  | nil => contradiction
  | cons u us ih =>
    rcases List.mem_cons.mp hi with rfl|hi
    · simp only [sweep]
      split
      · rename_i found
        obtain ⟨j,hj,test⟩ := List.any_eq_true.mp found
        exact ⟨j,hj,(ok _ _).mp test⟩
      exact ⟨_,List.mem_cons_self,false,rfl⟩
    obtain ⟨j,hj,b,eq⟩ := ih hi
    refine ⟨j,?_,b,eq⟩
    simp only [sweep]
    split
    · exact hj
    exact List.mem_cons_of_mem _ hj

variable {R : α → α → Prop}

theorem Compares.lower [Fintype α] [Nonempty α] (ok : Compares v hit) (edges : ∀ i, R (v false i) (v true i))
    (narrow : Thin R B) : (sweep hit (List.finRange n)).length ≤ B := by
  classical
  let xs := sweep hit (List.finRange n)
  let s := xs.toFinset
  obtain ⟨nodup,inj⟩ := ok.independent (List.finRange n)
  obtain ⟨left,right,cover,width⟩ := narrow.cover
  let f := fun i ↦ if v false i ∈ left then Sum.inl (v false i) else Sum.inr (v true i)
  have le : s.card ≤ (left.disjSum right).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i _
      rw [Finset.mem_coe]
      dsimp only [f]
      split
      · exact Finset.inl_mem_disjSum.mpr ‹_›
      exact Finset.inr_mem_disjSum.mpr ((cover _ _ (edges i)).resolve_left ‹_›)
    intro i hi j hj eq
    dsimp only [f] at eq
    split at eq <;> split at eq
    · exact inj false hi hj (Sum.inl.inj eq)
    · contradiction
    · contradiction
    exact inj true hi hj (Sum.inr.inj eq)
  rw [Finset.card_disjSum] at le
  rw [← List.toFinset_card_of_nodup nodup]
  exact le.trans width

theorem Compares.upper (ok : Compares v hit)
    (edges : ∀ a b, R a b → ∃ i, v false i = a ∧ v true i = b)
    (small : (sweep hit (List.finRange n)).length ≤ B) : Thin R (B+B) := by
  classical
  let s := (sweep hit (List.finRange n)).toFinset
  have le : s.card ≤ B := by
    rw [show s.card = _ from List.toFinset_card_of_nodup (ok.independent (List.finRange n)).1]
    exact small
  refine CoveredBy.thin (s := s.image (v false)) (t := s.image (v true)) ?_
    (Nat.add_le_add (Finset.card_image_le.trans le) (Finset.card_image_le.trans le))
  intro a b mem
  obtain ⟨i,rfl,rfl⟩ := edges _ _ mem
  obtain ⟨j,hj,c,eq⟩ := ok.maximal _ i (List.mem_finRange _)
  have inside : j ∈ s := List.mem_toFinset.mpr hj
  cases c
  · exact Or.inl (Finset.mem_image.mpr ⟨j,inside,eq.symm⟩)
  exact Or.inr (Finset.mem_image.mpr ⟨j,inside,eq.symm⟩)

end Matching

section Sample

variable {m n q k B : Nat} {Y : Fin n → Trace m}

noncomputable def ends (q k : Nat) (Y : Fin n → Trace m) (b : Bool) (i : Fin n) : Word m q :=
  restrict (relevant (observation m q) k (Set.range Y))
    (side (observation m q) k b (Y i))

def graph (q k : Nat) (Y : Fin n → Trace m) :=
  project (relevant (observation m q) k (Set.range Y)) (paired (observation m q) k (Set.range Y))

theorem drawn (q k : Nat) (Y : Fin n → Trace m) (i : Fin n) :
    graph q k Y (ends q k Y false i) (ends q k Y true i) :=
  ⟨_,_,⟨Y i,Set.mem_range_self i,rfl,rfl⟩,rfl,rfl⟩

theorem witness (a b : Word m q) (e : graph q k Y a b) :
    ∃ i, ends q k Y false i = a ∧ ends q k Y true i = b := by
  rcases e with ⟨u,v,⟨x,⟨i,rfl⟩,rfl,rfl⟩,rfl,rfl⟩
  exact ⟨i,rfl,rfl⟩

def link (q k : Nat) (Y : Fin n → Trace m) (b : Bool) :=
  same (key (observation m q) k b Y (fun _ ↦ true))

def adjacent (q k : Nat) (Y : Fin n → Trace m) (i j : Fin n) :=
  link q k Y false i j || link q k Y true i j

theorem link_iff (q k : Nat) (Y : Fin n → Trace m) (b : Bool) (i j : Fin n) :
    link q k Y b i j = true ↔ ends q k Y b i = ends q k Y b j := by
  have active (c) : hot (observation m q) k Y (fun _ ↦ true) c = true ↔
      relevant (observation m q) k (Set.range Y) c := by
    rw [hot_iff]
    constructor
    · rintro ⟨u,v,_,_,h⟩
      exact ⟨_,Set.mem_range_self u,_,Set.mem_range_self v,h⟩
    rintro ⟨x,⟨u,rfl⟩,y,⟨v,rfl⟩,h⟩
    exact ⟨u,v,rfl,rfl,h⟩
  rw [link,same,decide_eq_true_eq,ends,ends,agree,Finset.ext_iff]
  simp only [key,signature,Finset.mem_filter,Finset.mem_univ,true_and,Bool.and_eq_true,
    active,and_congr_right_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ iff_comm.trans Bool.eq_iff_iff.symm

theorem compares (q k : Nat) (Y : Fin n → Trace m) :
    Compares (ends q k Y) (adjacent q k Y) := by
  intro i j
  simp only [adjacent,Bool.or_eq_true,link_iff,Bool.exists_bool]

def width (q k : Nat) (Y : Fin n → Trace m) :=
  (sweep (adjacent q k Y) (List.finRange n)).length

def pass (q k B : Nat) (Y : Fin n → Trace m) : Bool :=
  (List.finRange n).all (fun i ↦ possible q k (Y i)) && decide (width q k Y ≤ B)

theorem pass_iff :
    pass q k B Y = true ↔ Clear q k (Set.range Y) ∧ width q k Y ≤ B := by
  simp [pass,Clear,Bool.and_eq_true]

theorem under (ok : Accept q k B Y) : pass q k B Y = true :=
  pass_iff.mpr ⟨ok.1,(compares q k Y).lower (drawn q k Y) ok.2⟩

theorem over (ok : pass q k B Y = true) : Accept q k (B+B) Y :=
  ⟨(pass_iff.mp ok).1,(compares q k Y).upper (witness (Y := Y) (k := k)) (pass_iff.mp ok).2⟩

end Sample

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel
