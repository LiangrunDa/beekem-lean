module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryBook

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Book

theorem sum_init (f : Index → Nat) (zero : f Index.empty = 0) (m : Nat → Index) (n : Nat) :
    ∑ i ∈ Finset.range (n+1), f (Function.update m n Index.empty i) =
      ∑ i ∈ Finset.range n, f (m i) := by
  rw [Finset.sum_range_succ, Function.update_self,zero,Nat.add_zero]
  exact Finset.sum_congr rfl (fun i hi ↦ congrArg f
    (Function.update_of_ne (Finset.mem_range.mp hi).ne _ _))

theorem sum_write (f : Index → Nat) (m : Nat → Index) {i n : Nat} (atSlot : i < n)
    (cell : Index) {added : Nat} (delta : f cell = f (m i) + added) :
    ∑ j ∈ Finset.range n, f (Function.update m i cell j) =
      (∑ j ∈ Finset.range n, f (m j)) + added := by
  let price := fun j ↦ if j = i then added else 0
  have cost : ∑ j ∈ Finset.range n, price j = added := by
    rw [Finset.sum_eq_single i (fun _ _ ne ↦ ite_eq_right ne)
      (fun bad ↦ False.elim (bad (Finset.mem_range.mpr atSlot)))]
    exact ite_eq_left rfl
  rw [← cost,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases eq : j = i
  · simp only [eq,Function.update_self,delta,price,ite_true]
  simp only [Function.update_of_ne eq,price,ite_eq_right eq,Nat.add_zero]

structure Person where
  book : Book
  id : Nat
  fresh : Bool
  frames : Nat

def enroll (s : Book) (x : Bits) : Person :=
  let out := s.people.intern x
  let offices := if out.fresh then Function.update s.folder out.slot Index.empty else s.folder
  ⟨⟨out.state, offices⟩,out.slot,out.fresh,out.frames+2⟩

structure Enrolled (s : Book) (x : Bits) (p : Person) : Prop where
  valid : Valid p.book
  grows : Extends s p.book
  found : p.book.people.lookup x = some p.id
  fresh : p.fresh = true ↔ s.people.lookup x = none
  number : p.book.people.used = s.people.used + if p.fresh then 1 else 0
  same : ∀ i < s.people.used, p.book.folder i = s.folder i
  init : p.fresh = true → p.id = s.people.used ∧ p.book.folder p.id = Index.empty
  count : p.book.files = s.files
  space : p.book.bits = s.bits + if p.fresh then x.size else 0
  charge : p.frames ≤ 6*x.size + 10

variable {s : Book} {x : Bits} {p : Person}

theorem enroll_spec (ok : Valid s) (x : Bits) : Enrolled s x (enroll s x) := by
  let a := s.people.intern x
  have h : Index.Stable s.people x a := Index.stable ok.people x
  have id : (enroll s x).id = a.slot := rfl
  have keep (i : Nat) (hi : i < s.people.used) : (enroll s x).book.folder i = s.folder i := by
    simp only [enroll]
    split
    · rename_i fresh
      exact Function.update_of_ne (show i ≠ a.slot by rw [h.next fresh]; exact hi.ne) _ _
    rfl
  have grow : Extends s (enroll s x).book := by
    constructor
    · exact fun hit ↦ h.old hit
    · intro x t k hit
      obtain ⟨p,z⟩ := (locate_iff ..).mp hit
      exact (locate_iff ..).mpr ⟨h.old p, by rw [keep k.who (ok.people.bound p)]; exact z⟩
    · intro k live
      exact ⟨live.1.trans_le h.grows.1,by rw [keep k.who live.1]; exact live.2⟩
  refine ⟨⟨h.valid,?_⟩, grow,h.found,h.fresh,h.slots,keep,?_,?_,?_,?_⟩
  · intro i hi
    change i < a.state.used at hi
    rw [h.slots] at hi
    by_cases prev : i < s.people.used
    · rw [keep _ prev]
      exact ok.office _ prev
    have fresh : a.fresh = true := by split at hi <;> first | assumption | omega
    have same : i = a.slot := by rw [h.next fresh]; split at hi <;> omega
    change (if a.fresh then Function.update s.folder a.slot Index.empty else s.folder) i |>.Valid
    rw [ite_eq_left fresh,same,Function.update_self]
    exact Index.valid_empty
  · intro fresh
    refine ⟨h.next fresh,?_⟩
    change a.fresh = true at fresh
    rw [id]
    change (if a.fresh then Function.update s.folder a.slot Index.empty else s.folder) a.slot = _
    rw [ite_eq_left fresh,Function.update_self]
  · change (∑ i ∈ Finset.range a.state.used, Index.used
      ((if a.fresh then Function.update s.folder a.slot Index.empty else s.folder) i)) = _
    rw [h.slots]
    split
    · rename_i fresh
      rw [h.next fresh]
      exact sum_init Index.used rfl _ _
    rfl
  · change a.state.bits + (∑ i ∈ Finset.range a.state.used, Index.bits
      ((if a.fresh then Function.update s.folder a.slot Index.empty else s.folder) i)) =
      s.bits + if a.fresh then x.size else 0
    rw [h.slots,h.space,bits]
    split
    · rename_i fresh
      rw [h.next fresh,sum_init Index.bits rfl]
      omega
    rfl
  · exact Nat.add_le_add_right h.cost 2

theorem Enrolled.bound (h : Enrolled s x p) : p.id < p.book.people.used :=
  h.valid.people.bound h.found

theorem Enrolled.same_live (h : Enrolled s x p) {k : Handle}
    (live : p.book.live k) : s.live k := by
  have old : k.who < s.people.used := by
    have who := live.1
    rw [h.number] at who
    split at who
    · rename_i fresh
      obtain ⟨eq,nil⟩ := h.init fresh
      by_contra! bad
      have same : k.who = p.id := by omega
      have no := live.2
      rw [same,nil] at no
      exact Nat.not_lt_zero _ no
    exact who
  exact ⟨old, by rw [← h.same _ old]; exact live.2⟩

end BeeKEMVariants.Dynamic.Directory.Book
