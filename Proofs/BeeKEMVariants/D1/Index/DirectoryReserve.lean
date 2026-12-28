module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryPerson

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Book

structure Result where
  book : Book
  slot : Handle
  fresh : Bool
  frames : Nat

def reserveAt (s : Book) (i : Nat) (t : Bits) : Result :=
  let out := (s.folder i).intern t
  ⟨⟨s.people, Function.update s.folder i out.state⟩,⟨i,out.slot⟩,out.fresh,out.frames + 2⟩

def reserve (s : Book) (x t : Bits) : Result :=
  let p := s.enroll x
  let out := p.book.reserveAt p.id t
  {out with frames := out.frames + p.frames + 1}

structure Reserved (s : Book) (x t : Bits) (out : Result) : Prop where
  valid : Valid out.book
  grows : Extends s out.book
  hit : out.book.locate x t = some out.slot
  fresh : out.fresh = true ↔ ¬s.live out.slot
  only : ∀ k, out.book.live k → s.live k ∨ k = out.slot
  number : out.book.files = s.files + if out.fresh then 1 else 0

variable {s : Book} {x t : Bits} {i : Nat} {o : Result}

theorem reserveAt_spec (ok : Valid s) (hit : s.people.lookup x = some i) (t : Bits) :
    let out := s.reserveAt i t
    Reserved s x t out ∧ out.book.people = s.people ∧
    out.book.bits = s.bits + (if out.fresh then t.size else 0) ∧
    out.frames ≤ 6*t.size + 10 := by
  have bound := ok.people.bound hit
  let a := (s.folder i).intern t
  have h : Index.Stable (s.folder i) t a := Index.stable (ok.office i bound) t
  let new := Function.update s.folder i a.state
  have same (j : Nat) (ne : j ≠ i) : new j = s.folder j := Function.update_of_ne ne _ _
  have eq : new i = a.state := Function.update_self ..
  have valid : Valid ⟨s.people,new⟩ := by
    refine ⟨ok.people,?_⟩
    intro j hj
    change (new j).Valid
    by_cases sameId : j = i
    · rw [sameId,eq]
      exact h.valid
    rw [same j sameId]
    exact ok.office _ hj
  have grows : Extends s ⟨s.people,new⟩ := by
    refine ⟨fun m ↦ m,?_,?_⟩
    · intro k z u found
      obtain ⟨owner,old⟩ := (locate_iff ..).mp found
      apply (locate_iff ..).mpr
      refine ⟨owner,?_⟩
      change (new u.who).lookup z = _
      by_cases sameId : u.who = i
      · rw [sameId] at old ⊢
        rw [eq]
        exact h.old old
      rw [same _ sameId]
      exact old
    · intro u live
      refine ⟨live.1,?_⟩
      have prev := live.2
      change u.ticket < (new u.who).used
      by_cases sameId : u.who = i
      · rw [sameId] at prev ⊢
        rw [eq]
        exact prev.trans_le h.grows.1
      rw [same _ sameId]
      exact prev
  refine ⟨⟨valid,grows,(locate_iff ..).mpr ⟨hit,?_⟩,?_,?_,?_⟩,rfl,?_,Nat.add_le_add_right h.cost 2⟩
  · change (new i).lookup t = some a.slot
    rw [eq]
    exact h.found
  · change a.fresh = true ↔ ¬(i < s.people.used ∧ a.slot < (s.folder i).used)
    constructor
    · intro fresh live
      exact live.2.ne (h.next fresh)
    intro fail
    cases isNew : a.fresh
    · exact False.elim (fail ⟨bound, (ok.office i bound).bound (h.reused isNew).2⟩)
    rfl
  · rintro ⟨j,b⟩ ⟨who,ticket⟩
    change b < (new j).used at ticket
    by_cases sameId : j = i
    · subst j
      rw [eq,h.slots] at ticket
      by_cases old : b < (s.folder i).used
      · exact .inl ⟨who,old⟩
      right
      change Handle.mk i b = Handle.mk i a.slot
      split at ticket
      · rename_i fresh
        rw [h.next fresh,show b = (s.folder i).used by omega]
      omega
    rw [same _ sameId] at ticket
    exact .inl ⟨who,ticket⟩
  · exact sum_write Index.used s.folder bound a.state h.slots
  · change s.people.bits + (∑ j ∈ Finset.range s.people.used, (new j).bits) = _
    rw [show (∑ j ∈ Finset.range s.people.used, (new j).bits) =
        (∑ j ∈ Finset.range s.people.used, (s.folder j).bits) +
          (if a.fresh then t.size else 0) from sum_write Index.bits s.folder bound a.state h.space]
    exact (Nat.add_assoc ..).symm

theorem reserve_spec (ok : Valid s) (x t : Bits) :
    let out := s.reserve x t
    Reserved s x t out ∧ out.book.people.used ≤ s.people.used + 1 ∧
    out.book.bits ≤ s.bits + x.size + t.size ∧
    out.frames ≤ 6*(x.size+t.size) + 21 := by
  let p := s.enroll x
  let a := p.book.reserveAt p.id t
  have h : Enrolled s x p := enroll_spec ok x
  obtain ⟨done,people,space,cost⟩ := reserveAt_spec h.valid h.found t
  refine ⟨⟨done.valid,h.grows.trans done.grows,done.hit,?_,?_,?_⟩,?_,?_,?_⟩
  · exact done.fresh.trans (not_congr ⟨h.same_live, fun live ↦ h.grows.live live⟩)
  · intro k live
    exact (done.only k live).imp_left h.same_live
  · exact done.number.trans (by rw [h.count]; rfl)
  · change a.book.people.used ≤ _
    dsimp only [a]
    rw [people,h.number]
    split <;> omega
  · change (p.book.reserveAt p.id t).book.bits ≤ _
    rw [space,h.space]
    split <;> split <;> omega
  · have prior := h.charge
    change (p.book.reserveAt p.id t).frames + p.frames + 1 ≤ _
    omega

theorem Reserved.isNew (h : Reserved s x t o) (ok : Valid s) :
    o.fresh = true ↔ s.locate x t = none := by
  rw [h.fresh]
  cases prev : s.locate x t with
  | some id =>
    have eq := Option.some.inj ((h.grows.hit prev).symm.trans h.hit)
    have live := ok.hit prev
    rw [eq] at live
    simp [live]
  | none =>
    refine iff_of_true (fun old ↦ ?_) rfl
    obtain ⟨y,z,hit⟩ := (ok.live_iff _).mp old
    obtain ⟨rfl,rfl⟩ := h.valid.unique h.hit (h.grows.hit hit)
    rw [prev] at hit
    contradiction

theorem Reserved.existing {k : Handle} (h : Reserved s x t o) (prev : s.locate x t = some k) :
    o.slot = k := Option.some.inj (h.hit.symm.trans (h.grows.hit prev))

end BeeKEMVariants.Dynamic.Directory.Book
