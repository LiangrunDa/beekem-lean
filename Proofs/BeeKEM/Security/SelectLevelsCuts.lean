module

public import Proofs.BeeKEM.Security.SelectLevelsLogBudget

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Cut

variable {α : Type} (rank : α → Nat) (A B : Finset α) (r : Nat)

def cost (u : Nat) : Nat :=
  (A.filter fun a ↦ rank a < u).card + (B.filter fun b ↦ u ≤ rank b).card

def Pairs : Prop :=
  ∃ E : Finset (α × α), E.card = r ∧ Set.InjOn Prod.fst (E : Set (α × α)) ∧
    Set.InjOn Prod.snd (E : Set (α × α)) ∧
    ∀ x ∈ E, x.1 ∈ A ∧ x.2 ∈ B ∧ rank x.1 ≤ rank x.2

variable {rank A B r}

theorem Pairs.le (ok : Pairs rank A B r) (u : Nat) : r ≤ cost rank A B u := by
  obtain ⟨E,rfl,left,right,ok⟩ := ok
  let p := fun x : α × α ↦ rank x.1 < u
  rw [← E.card_filter_add_card_filter_not p]
  apply Nat.add_le_add
  · apply Finset.card_le_card_of_injOn Prod.fst _
      (left.mono (Finset.coe_subset.mpr (Finset.filter_subset p E)))
    intro x hx
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(ok x mem).1,lt⟩
  · apply Finset.card_le_card_of_injOn Prod.snd _
      (right.mono (Finset.coe_subset.mpr (Finset.filter_subset _ E)))
    intro x hx
    obtain ⟨mem,ge⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(ok x mem).2.1,(not_lt.mp ge).trans (ok x mem).2.2⟩

variable [DecidableEq α] {a b : α}

theorem Pairs.add (pairs : Pairs rank (A.erase a) (B.erase b) r)
    (ha : a ∈ A) (hb : b ∈ B) (le : rank a ≤ rank b) : Pairs rank A B (r+1) := by
  obtain ⟨E,rfl,left,right,ok⟩ := pairs
  have fresh : (a,b) ∉ E := fun h ↦ (Finset.mem_erase.mp (ok _ h).1).1 rfl
  refine ⟨insert (a,b) E,Finset.card_insert_of_notMem fresh,?_,?_,?_⟩
  · rw [Finset.coe_insert,Set.injOn_insert fresh]
    exact ⟨left,fun ⟨x,hx,eq⟩ ↦ (Finset.mem_erase.mp (ok x hx).1).1 eq⟩
  · rw [Finset.coe_insert,Set.injOn_insert fresh]
    exact ⟨right,fun ⟨x,hx,eq⟩ ↦ (Finset.mem_erase.mp (ok x hx).2.1).1 eq⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|old
  · exact ⟨ha,hb,le⟩
  obtain ⟨fa,fb,h⟩ := ok x old
  exact ⟨(Finset.mem_erase.mp fa).2,(Finset.mem_erase.mp fb).2,h⟩

theorem pairs_iff {N : Nat} (bound : ∀ x, rank x < N) :
    Pairs rank A B r ↔ ∀ u ≤ N, r ≤ cost rank A B u := by
  refine ⟨fun p u _ ↦ p.le u, ?_⟩
  induction r generalizing A B with
  | zero =>
    exact fun _ ↦ ⟨∅,rfl,by simp,by simp,fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | succ r ih =>
    intro many
    have nonempty : A.Nonempty := by
      have h := many N le_rfl
      by_contra no
      rw [Finset.not_nonempty_iff_eq_empty.mp no] at h
      simp [cost,fun x ↦ (bound x).not_ge] at h
    obtain ⟨a,ha,first⟩ := A.exists_min_image rank nonempty
    let C := B.filter fun b ↦ rank a ≤ rank b
    have large : r+1 ≤ C.card := by
      have h := many (rank a) (bound a).le
      have empty : (A.filter fun x ↦ rank x < rank a) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun x mem ↦ by
          obtain ⟨inA,lt⟩ := Finset.mem_filter.mp mem
          exact lt.not_ge (first x inA)
      simpa only [cost,empty,Finset.card_empty,zero_add] using h
    obtain ⟨b,hb,next⟩ := C.exists_min_image rank (Finset.card_pos.mp ((Nat.succ_pos r).trans_le large))
    obtain ⟨inB,le⟩ := Finset.mem_filter.mp hb
    refine Pairs.add (ih ?_) ha inB le
    intro u hu
    unfold cost
    rw [Finset.filter_erase,Finset.filter_erase]
    by_cases late : rank b < u
    · have out : b ∉ B.filter (fun x ↦ u ≤ rank x) :=
        fun h ↦ late.not_ge (Finset.mem_filter.mp h).2
      rw [Finset.erase_eq_of_notMem out]
      have h := many u hu
      unfold cost at h
      have left := Finset.card_erase_add_one (show a ∈ A.filter (fun x ↦ rank x < u) from
        Finset.mem_filter.mpr ⟨ha,le.trans_lt late⟩)
      omega
    · have sub : C.erase b ⊆ (B.filter fun x ↦ u ≤ rank x).erase b := by
        intro x mem
        obtain ⟨ne,inC⟩ := Finset.mem_erase.mp mem
        exact Finset.mem_erase.mpr ⟨ne, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp inC).1,
          (not_lt.mp late).trans (next x inC)⟩⟩
      have h := Finset.card_le_card sub
      have er := Finset.card_erase_add_one hb
      omega

end Cut

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
