module

public import Proofs.BeeKEM.Security.GeneralExpansion

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {t : Tree U P} {M R : Finset U}
  {x : U} {ms ns : List (Message U P)} {k : P.PK}

def addedUsers (ms : List (Message U P)) : Finset U := (ms.filterMap Message.added).toFinset

def removedUsers (ms : List (Message U P)) : Finset U := (ms.filterMap Message.removed).toFinset

theorem mem_addedUsers : x ∈ addedUsers ms ↔ ∃ m ∈ ms, m.Adds x := by
  have eq (m : Message U P) : m.added = some x ↔ m.Adds x := by
    cases m <;> simp [Message.added, Message.Adds, eq_comm]
  simp [addedUsers, List.mem_filterMap, eq]

theorem mem_removedUsers : x ∈ removedUsers ms ↔ ∃ m ∈ ms, m.Removes x := by
  have eq (m : Message U P) : m.removed = some x ↔ m.Removes x := by
    cases m <;> simp [Message.removed, Message.Removes, eq_comm]
  simp [removedUsers, List.mem_filterMap, eq]

theorem addedUsers_mono (incl : ∀ m ∈ ms, m ∈ ns) : addedUsers ms ⊆ addedUsers ns := by
  intro x hx
  obtain ⟨m, hm, he⟩ := mem_addedUsers.mp hx
  exact mem_addedUsers.mpr ⟨m, incl m hm, he⟩

theorem removedUsers_mono (incl : ∀ m ∈ ms, m ∈ ns) : removedUsers ms ⊆ removedUsers ns := by
  intro x hx
  obtain ⟨m, hm, he⟩ := mem_removedUsers.mp hx
  exact mem_removedUsers.mpr ⟨m, incl m hm, he⟩

theorem marked.witness (h : marked M t = true) : ∃ x ∈ M, t.key x ≠ none := by
  induction t with
  | leaf x p => exact ⟨x, by simpa [marked] using h, by simp [Tree.key]⟩
  | node l r w il ir =>
    rw [marked, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨x, hx, hl⟩ := il h
      exact ⟨x, hx, fun e ↦ hl (Tree.none_children e).1⟩
    · obtain ⟨x, hx, hr⟩ := ir h
      exact ⟨x, hx, fun e ↦ hr (Tree.none_children e).2⟩
  | _ => contradiction

namespace sweep

theorem remove (M : Finset U) (t : Tree U P) (x : U) :
    sweep M (t.removeMember x) = (sweep M t).removeMember x := by
  induction t with
  | leaf => simp only [Tree.removeMember, sweep]; split <;> rfl
  | node a b w ia ib =>
    have eq := key M (a.node b w) x
    rw [sweep] at eq
    rw [Tree.removeMember, sweep, Tree.removeMember, eq]
    split <;> simp [sweep, ia, ib]
  | _ => rfl

theorem reblank (M : Finset U) (t : Tree U P) (xs : List U) :
    sweep M (Batch.reblank t xs) = Batch.reblank (sweep M t) xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    change sweep M (Batch.reblank (t.removeMember x) xs) =
      Batch.reblank ((sweep M t).removeMember x) xs
    rw [ih, remove]

theorem reblank_sdiff (M : Finset U) (t : Tree U P) (xs : List U) :
    Batch.reblank (sweep (M \ xs.toFinset) t) xs = Batch.reblank (sweep M t) xs := by
  have clean : marked (M ∩ xs.toFinset) (Batch.reblank t xs) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨x, hx, live⟩ := marked.witness h
    have mem := List.mem_toFinset.mp (Finset.mem_inter.mp hx).2
    simp [Batch.key_reblank, mem] at live
  rw [← reblank, ← reblank]
  have eq := compose (M \ xs.toFinset) (M ∩ xs.toFinset) (Batch.reblank t xs)
  rwa [of_clear clean, Finset.sdiff_union_inter] at eq

theorem merge (unique : (Batch.pass t ms).Unique) :
    Batch.merge t ms =
      Batch.finish (Batch.reblank (sweep (addedUsers ms) (Batch.pass t ms))
        (ms.filterMap Message.removed)) := by
  have eq : ((ms.filterMap Message.added).eraseDups.filter
      (fun x ↦ x ∉ ms.filterMap Message.removed)).toFinset =
      addedUsers ms \ (ms.filterMap Message.removed).toFinset := by
    ext x
    simp [addedUsers]
  unfold Batch.merge
  dsimp only
  rw [reorder unique, eq, reblank_sdiff]

end sweep

def retiredSlots (M R : Finset U) (k : P.PK) : Tree U P → Tree (Option U) P
  | .empty => .empty
  | .tomb x => .tomb (some x)
  | .leaf x _ => if x ∈ R then .tomb (some x) else .leaf (if x ∈ M then none else some x) k
  | .node a b _ => .node (retiredSlots M R k a) (retiredSlots M R k b) []

namespace retiredSlots

@[simp] theorem empty (M : Finset U) (k : P.PK) (t : Tree U P) :
    retiredSlots M ∅ k t = slots M k t := by
  induction t <;> simp_all [retiredSlots, slots]

@[simp] theorem depth (M R : Finset U) (k : P.PK) (t : Tree U P) :
    (retiredSlots M R k t).depth = t.depth := by
  induction t with
  | leaf => rw [retiredSlots]; split <;> rfl
  | _ => simp_all [retiredSlots, Tree.depth]

@[simp] theorem space (M R : Finset U) (k : P.PK) (t : Tree U P) :
    (retiredSlots M R k t).space = t.space := by
  induction t with
  | leaf => rw [retiredSlots]; split <;> rfl
  | _ => simp_all [retiredSlots, Tree.space]

@[simp] theorem skeleton_eq (M R : Finset U) (k p : P.PK) (t : Tree U P) :
    retiredSlots M R k (skeleton p t) = retiredSlots M R k t := by
  induction t <;> simp_all [skeleton, retiredSlots]

@[simp] theorem vacant (M R : Finset U) (k : P.PK) (d : Nat) :
    retiredSlots M R k (Tree.vacant d) = Tree.vacant d := by
  induction d <;> simp_all [Tree.vacant, retiredSlots]

theorem grow (M R : Finset U) (k : P.PK) (t : Tree U P) :
    retiredSlots M R k t.grow = (retiredSlots M R k t).grow := by
  unfold Tree.grow
  rw [space]
  split <;> simp [retiredSlots]

theorem fill (hx : x ∈ M) (out : x ∉ R) (k : P.PK) (t : Tree U P) (p : P.PK) :
    retiredSlots M R k (t.fill x p) = (retiredSlots M R k t).fill none k := by
  induction t with
  | node a b w ia ib =>
    rw [Tree.fill, retiredSlots, Tree.fill, space, space]
    split_ifs <;> simp [retiredSlots, ia, ib]
  | empty => simp [Tree.fill, retiredSlots, hx, out]
  | leaf y q =>
    change retiredSlots M R k (.leaf y q) = (retiredSlots M R k (.leaf y q)).fill none k
    rw [retiredSlots]
    split <;> rfl
  | tomb => rfl

theorem add (hx : x ∈ M) (out : x ∉ R) (k : P.PK) (t : Tree U P) (p : P.PK) :
    retiredSlots M R k (t.addMember x p) = (retiredSlots M R k t).addMember none k := by
  rw [Tree.addMember, grow, fill hx out, grow, Tree.addMember]

theorem splice (M R : Finset U) (k : P.PK) (t : Tree U P) (x : U) (m : Patch P)
    (ds : List P.PK) : retiredSlots M R k (t.splice x m ds) = retiredSlots M R k t := by
  have eq := congrArg (retiredSlots M R k) (skeleton.splice k t x m ds)
  simpa only [skeleton_eq] using eq

theorem absent (M R : Finset U) (k : P.PK) (noneHere : t.key x = none) :
    retiredSlots M (insert x R) k t = retiredSlots M R k t := by
  induction t with
  | leaf =>
    simp [Tree.key] at noneHere
    simp [retiredSlots, Ne.symm noneHere]
  | node a b w ia ib =>
    obtain ⟨ha, hb⟩ := Tree.none_children noneHere
    rw [retiredSlots, retiredSlots, ia ha, ib hb]
  | _ => rfl

theorem remove (M R : Finset U) (k : P.PK) (t : Tree U P) (x : U) :
    retiredSlots M R k (t.removeMember x) = retiredSlots M (insert x R) k t := by
  induction t with
  | leaf y p =>
    by_cases same : y = x <;> simp [Tree.removeMember, retiredSlots, same, Ne.symm]
  | node a b w ia ib =>
    rw [Tree.removeMember]
    split
    · exact (absent M R k ‹_›).symm
    · rw [retiredSlots, retiredSlots, ia, ib]
  | _ => rfl

theorem pass (M R : Finset U) (k : P.PK) (t : Tree U P)
    (apart : ∀ x ∈ addedUsers ms, x ∉ R ∪ removedUsers ms)
    (tags : addedUsers ms ⊆ M) :
    retiredSlots M R k (Batch.pass t ms) =
      (slots.insert k)^[(incoming t ms).card] (retiredSlots M (R ∪ removedUsers ms) k t) := by
  induction ms generalizing t with
  | nil => simp [Batch.pass, incoming, removedUsers]
  | cons a ms ih =>
    have incl (m) (hm : m ∈ ms) := List.mem_cons_of_mem a hm
    have next := fun t ↦ ih t
      (fun x hx he ↦ apart _ (addedUsers_mono incl hx)
        (Finset.union_subset_union (Finset.Subset.refl _) (removedUsers_mono incl) he))
      ((addedUsers_mono incl).trans tags)
    change retiredSlots M R k (Batch.pass (Batch.applyOne t a) ms) = _
    rw [next]
    cases a with
    | remove u ds =>
      have hu : u ∉ addedUsers ms := by
        intro mem
        exact apart u (addedUsers_mono incl mem) (Finset.mem_union_right _ (mem_removedUsers.mpr
          ⟨_, List.mem_cons_self .., rfl⟩))
      have eq : incoming t (.remove u ds :: ms) = incoming (t.removeMember u) ms := by
        ext y
        change y ∈ (addedUsers ms).filter (fun z ↦ t.key z = none) ↔
          y ∈ (addedUsers ms).filter (fun z ↦ (t.removeMember u).key z = none)
        by_cases he : y = u <;> simp [Tree.key_remove, he, hu]
      rw [Batch.applyOne, remove, eq]
      simp [removedUsers, Message.removed]
    | update u m ds =>
      have eq : incoming t (.update u m ds :: ms) = incoming (t.splice u m ds) ms := by
        ext y
        simp [incoming, Message.added]
      rw [Batch.applyOne, splice, eq]
      rfl
    | add u p =>
      have fresh : u ∈ addedUsers (.add u p :: ms) :=
        mem_addedUsers.mpr ⟨_, List.mem_cons_self .., rfl⟩
      have out : u ∉ R ∪ removedUsers ms := by
        simpa only [removedUsers, Message.removed, List.filterMap_cons] using apart u fresh
      have rem : removedUsers (.add u p :: ms) = removedUsers ms := rfl
      rw [Batch.applyOne, rem]
      split
      · rename_i missing
        have eq : incoming t (.add u p :: ms) = insert u (incoming (t.addMember u p) ms) := by
          ext y
          by_cases he : y = u <;>
            simp [incoming, Message.added, Tree.key_add _ _ _ _ missing, he, missing]
        have un : u ∉ incoming (t.addMember u p) ms := by
          simp [incoming, Tree.key_add _ _ _ _ missing]
        rw [eq, Finset.card_insert_of_notMem un, Function.iterate_succ_apply, add (tags fresh) out]
        rfl
      · rename_i present
        have eq : incoming t (.add u p :: ms) = incoming t ms := by
          ext y
          by_cases he : y = u <;> simp [incoming, Message.added, he, present]
        rw [eq]

theorem slots_pass (M : Finset U) (k : P.PK) (t : Tree U P)
    (apart : ∀ x ∈ addedUsers ms, x ∉ removedUsers ms) (tags : addedUsers ms ⊆ M) :
    slots M k (Batch.pass t ms) =
      (slots.insert k)^[(incoming t ms).card] (retiredSlots M (removedUsers ms) k t) := by
  simpa only [empty, Finset.empty_union] using pass M ∅ k t (by simpa using apart) tags

end retiredSlots
end Proofs.BeeKEM.Security
