module

public import Proofs.BeeKEM.Security.GeneralSweep

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {t b : Tree U P} {M : Finset U} {k : P.PK}
  {x : U} {ms ns : List (Message U P)} {N : Network U P} {s all : View}

def NoRemovals (N : Network U P) (s : View) : Prop :=
  ∀ i ∈ s, (N.msg i).removed = none

theorem NoRemovals.subset (h : NoRemovals N all) (sub : s ⊆ all) : NoRemovals N s :=
  fun _ hi ↦ h _ (sub hi)

theorem NoRemovals.stable (h : NoRemovals N s) : NoReadd N s := by
  intro i hi _ _ _ x rem
  have no := h i hi
  cases eq : N.msg i <;> simp [eq, Message.removed, Message.Removes] at no rem

variable [DecidableEq U]

def slots (M : Finset U) (k : P.PK) : Tree U P → Tree (Option U) P
  | .empty => .empty
  | .tomb x => .tomb (some x)
  | .leaf x _ => .leaf (if x ∈ M then none else some x) k
  | .node a b _ => .node (slots M k a) (slots M k b) []

def incoming (t : Tree U P) (ms : List (Message U P)) : Finset U :=
  (ms.filterMap Message.added).toFinset.filter (fun x ↦ t.key x = none)

theorem incoming_mono (t : Tree U P) (incl : ∀ m ∈ ms, m ∈ ns) :
    incoming t ms ⊆ incoming t ns := by
  intro x hx
  obtain ⟨mem, absent⟩ := Finset.mem_filter.mp hx
  obtain ⟨m, hm, eq⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mem)
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_filterMap.mpr
    ⟨m, incl _ hm, eq⟩), absent⟩

namespace slots

@[simp] theorem depth (M : Finset U) (k : P.PK) (t : Tree U P) :
    (slots M k t).depth = t.depth := by
  induction t <;> simp_all [slots, Tree.depth]

@[simp] theorem space (M : Finset U) (k : P.PK) (t : Tree U P) :
    (slots M k t).space = t.space := by
  induction t <;> simp_all [slots, Tree.space]

@[simp] theorem skeleton_eq (M : Finset U) (k p : P.PK) (t : Tree U P) :
    slots M k (skeleton p t) = slots M k t := by
  induction t <;> simp_all [skeleton, slots]

@[simp] theorem vacant (M : Finset U) (k : P.PK) (d : Nat) :
    slots M k (Tree.vacant d) = Tree.vacant d := by
  induction d <;> simp_all [Tree.vacant, slots]

theorem grow (M : Finset U) (k : P.PK) (t : Tree U P) :
    slots M k t.grow = (slots M k t).grow := by
  unfold Tree.grow
  rw [space]
  split <;> simp [slots]

theorem fill (hx : x ∈ M) (k : P.PK) (t : Tree U P) (p : P.PK) :
    slots M k (t.fill x p) = (slots M k t).fill none k := by
  induction t with
  | node a b w ia ib =>
    rw [Tree.fill, slots, Tree.fill, space, space]
    split_ifs <;> simp [slots, ia, ib]
  | empty => simp [Tree.fill, slots, hx]
  | _ => rfl

theorem add (hx : x ∈ M) (k : P.PK) (t : Tree U P) (p : P.PK) :
    slots M k (t.addMember x p) = (slots M k t).addMember none k := by
  rw [Tree.addMember, grow, fill hx, grow, Tree.addMember]

theorem splice (M : Finset U) (k : P.PK) (t : Tree U P) (x : U) (m : Patch P)
    (ds : List P.PK) : slots M k (t.splice x m ds) = slots M k t := by
  have eq := congrArg (slots M k) (skeleton.splice k t x m ds)
  simpa only [skeleton_eq] using eq

def insert (k : P.PK) (t : Tree (Option U) P) := t.addMember none k

theorem pass (M : Finset U) (k : P.PK) (t : Tree U P)
    (noneRemoved : ∀ m ∈ ms, m.removed = none)
    (tags : ∀ x ∈ ms.filterMap Message.added, x ∈ M) :
    slots M k (Batch.pass t ms) = (insert k)^[(incoming t ms).card] (slots M k t) := by
  induction ms generalizing t with
  | nil => simp [Batch.pass, incoming]
  | cons a ms ih =>
    have no := noneRemoved a (List.mem_cons_self ..)
    have tags' (x) (hx : x ∈ ms.filterMap Message.added) : x ∈ M := by
      obtain ⟨m, hm, he⟩ := List.mem_filterMap.mp hx
      exact tags x (List.mem_filterMap.mpr ⟨m, List.mem_cons_of_mem _ hm, he⟩)
    have next := fun t ↦ ih t (fun m hm ↦ noneRemoved _ (List.mem_cons_of_mem _ hm)) tags'
    change slots M k (Batch.pass (Batch.applyOne t a) ms) = _
    rw [next]
    cases a with
    | remove => contradiction
    | update u m ds =>
      have eq : incoming t (.update u m ds :: ms) = incoming (t.splice u m ds) ms := by
        ext y
        simp [incoming, Message.added]
      rw [Batch.applyOne, splice, eq]
    | add u p =>
      have mark : u ∈ M := tags u (List.mem_filterMap.mpr ⟨_, List.mem_cons_self .., rfl⟩)
      rw [Batch.applyOne]
      split
      · rename_i absent
        have eq : incoming t (.add u p :: ms) = Insert.insert u (incoming (t.addMember u p) ms) := by
          ext y
          by_cases he : y = u <;>
            simp [incoming, Message.added, Tree.key_add _ _ _ _ absent, he, absent]
        have out : u ∉ incoming (t.addMember u p) ms := by
          simp [incoming, Tree.key_add _ _ _ _ absent]
        rw [eq, Finset.card_insert_of_notMem out, Function.iterate_succ_apply, add mark]
        rfl
      · rename_i present
        have eq : incoming t (.add u p :: ms) = incoming t ms := by
          ext y
          by_cases he : y = u <;> simp [incoming, Message.added, he, present]
        rw [eq]

end slots

omit [DecidableEq U] in

def Fills : Tree (Option U) P → Tree (Option U) P → Prop
  | .empty, .empty => True
  | .empty, .leaf y _ => y = none
  | .tomb x, .tomb y | .leaf x _, .leaf y _ => x = y
  | .node a b _, .node l r _ => Fills a l ∧ Fills b r
  | _, _ => False

inductive Expansion (b : Tree (Option U) P) : Tree (Option U) P → Prop where
  | same {t : Tree (Option U) P} : Fills b t → Expansion b t
  | larger {l r : Tree (Option U) P} {w : List (Version P)} : Expansion b l → l.space = false → Expansion b (.node l r w)

namespace Fills

variable {a d : Tree (Option U) P}

omit [DecidableEq U] in
theorem refl (t : Tree (Option U) P) : Fills t t := by
  induction t <;> simp_all [Fills]

omit [DecidableEq U] in
theorem fill (h : Fills a d) (p : P.PK) : Fills a (d.fill none p) := by
  induction d generalizing a with
  | node l r w il ir =>
    cases a <;> simp only [Fills] at h
    rw [Tree.fill]
    split_ifs
    · exact ⟨h.1, ir h.2⟩
    · exact ⟨il h.1, h.2⟩
    · exact h
  | _ => cases a <;> simp_all [Tree.fill, Fills]

omit [DecidableEq U] in
theorem depth (h : Fills a d) : a.depth = d.depth := by
  induction d generalizing a with
  | node _ _ _ il _ =>
    cases a <;> simp only [Fills] at h
    exact congrArg Nat.succ (il h.1)
  | _ => cases a <;> simp_all [Fills, Tree.depth]

theorem clear (h : Fills (slots M k b) (slots M k t)) (clean : marked M t = false) :
    seats b = seats t ∧ b.space = t.space := by
  induction b generalizing t with
  | node a d w ia id =>
    cases t <;> simp only [slots, Fills] at h
    simp only [marked, Bool.or_eq_false_iff] at clean
    obtain ⟨sa, ha⟩ := ia h.1 clean.1
    obtain ⟨sd, hd⟩ := id h.2 clean.2
    simp [seats, Tree.space, sa, sd, ha, hd]
  | _ => cases t <;> simp_all [slots, Fills, marked, seats, Tree.space]

theorem old (h : Fills (slots M k b) (slots M k t)) (hx : x ∉ M) (mem : b.Member x) :
    t.Member x := by
  induction b generalizing t with
  | node a d w ia id =>
    cases t <;> simp only [slots, Fills] at h
    rename_i l r z
    obtain ⟨p, hp⟩ := mem
    by_cases ha : a.key x = none
    · obtain ⟨q, hq⟩ := id h.2 ⟨p, by simpa [Tree.key, ha] using hp⟩
      cases hl : l.key x with
      | none => exact ⟨q, by simp [Tree.key, hl, hq]⟩
      | some y => exact ⟨y, by simp [Tree.key, hl]⟩
    · obtain ⟨q, hq⟩ := ia h.1 (Option.ne_none_iff_exists'.mp ha)
      exact ⟨q, by simp [Tree.key, hq]⟩
  | leaf => cases t <;> simp_all [slots, Fills, Tree.Member, Tree.key]
  | _ => obtain ⟨_, he⟩ := mem; contradiction

end Fills

namespace Expansion

variable {a d : Tree (Option U) P}

omit [DecidableEq U] in
theorem grow (h : Expansion a d) : Expansion a d.grow := by
  unfold Tree.grow
  split
  · exact h
  · exact larger h (Bool.eq_false_iff.mpr ‹_›)

omit [DecidableEq U] in
theorem fill (h : Expansion a d) (p : P.PK) : Expansion a (d.fill none p) := by
  cases h with
  | same fills => exact same (fills.fill p)
  | larger h full =>
    rw [Tree.fill]
    split_ifs with right left
    · exact larger h full
    · simp [full] at left
    · exact larger h full

omit [DecidableEq U] in
theorem iterate {i j : Nat} (k : P.PK) (a : Tree (Option U) P) (le : i ≤ j) :
    Expansion ((slots.insert k)^[i] a) ((slots.insert k)^[j] a) := by
  induction j, le using Nat.le_induction with
  | base => exact same (Fills.refl _)
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.grow.fill k).grow

theorem old (h : Expansion (slots M k b) (slots M k t)) (hx : x ∉ M) (mem : b.Member x) :
    t.Member x := by
  induction t with
  | node a d w ia _ =>
    rw [slots] at h
    cases h with
    | same hf => exact Fills.old (t := .node a d w) hf hx mem
    | larger he =>
      obtain ⟨p, hp⟩ := ia he
      exact ⟨p, by simp [Tree.key, hp]⟩
  | _ => cases h with | same hf => exact Fills.old hf hx mem

theorem full (h : Expansion (slots M k b) (slots M k t))
    (before : b.space = true) (after : t.space = false) : marked M t = true := by
  have finish {v : Tree U P} (hf : Fills (slots M k b) (slots M k v)) (out : v.space = false) :
      marked M v = true := by
    by_contra no
    have eq := (hf.clear (Bool.eq_false_iff.mpr no)).2
    simp [before, out] at eq
  induction t with
  | node a d w ia _ =>
    rw [slots] at h
    cases h with
    | same hf => exact finish (v := .node a d w) hf after
    | larger he ha =>
      have mark := ia he (by simpa using ha)
      simp [marked, mark]
  | _ => cases h with | same hf => exact finish hf after

end Expansion
end Proofs.BeeKEM.Security
