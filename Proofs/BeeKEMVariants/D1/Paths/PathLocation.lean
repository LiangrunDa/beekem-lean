module

public import Proofs.BeeKEMVariants.D1.Paths.PathTrace

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Path
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster

variable {Q M n i j x : ℕ} {q : Fin Q} {v : Version Q M} {c : Change}
  {pos : ℕ → Option ℕ} {s : View} {g : Variants.C1.History (Fin M)}
  {a : Variants.C1.Event (Fin M)} {creator : Fin M} {r : Request (Fin M)} {db : Book Q M}

def move (n : ℕ) (i : ℕ) : Change → Option ℕ
  | .keep => some i
  | .grow => some (if i = n then 2*n else i)
  | .replace k => if i = k then none else some i
  | .shrink k => if i = k then none else some (afterShrink n k i)

def created (n : ℕ) : Change → Option ℕ
  | .grow => some (2*n+1)
  | .replace k => some k
  | _ => none

def advance (n j : ℕ) (c : Change) (x : ℕ) (old : Option ℕ) : Option ℕ :=
  if x = j then created n c else old.bind (fun i ↦ move n i c)

def fromSlot (n : ℕ) (i : ℕ) : Change → Option ℕ
  | .keep => some i
  | .grow => if i = 2*n+1 then none else if i = 2*n then some n else some i
  | .replace k => if i = k then none else some i
  | .shrink k => some (beforeShrink n k i)

theorem advance_spec {old : Option ℕ} (legal : Legal n c)
    (valid : ∀ p, old = some p → p ∈ leaves n) (fresh : x = j → old = none) :
    advance n j c x old = some i ↔ i ∈ leaves (nextSize n c) ∧
      (fromSlot n i c).elim (x = j) (fun p ↦ old = some p) := by
  cases c with
  | keep =>
    cases old with
    | none => simp [advance,created,fromSlot]
    | some p =>
      have neq : x ≠ j := by simpa using fresh
      have b := leaf_iff.mp (valid _ rfl)
      simp [advance,neq,move,nextSize,fromSlot]
      omega
  | grow =>
    cases old with
    | none =>
      simp only [advance,created,fromSlot,nextSize,leaf_iff]
      split_ifs <;> simp_all <;> omega
    | some p =>
      have neq : x ≠ j := by simpa using fresh
      have b := leaf_iff.mp (valid _ rfl)
      simp only [advance,neq,ite_false,move,fromSlot,nextSize,leaf_iff,Option.bind_some]
      split_ifs <;> simp_all <;> omega
  | replace k =>
    have h := leaf_iff.mp legal
    cases old with
    | none =>
      simp only [advance,created,fromSlot,nextSize,leaf_iff]
      split_ifs <;> simp_all
      omega
    | some p =>
      have neq : x ≠ j := by simpa using fresh
      have b := leaf_iff.mp (valid _ rfl)
      simp only [advance,neq,ite_false,move,fromSlot,nextSize,leaf_iff,Option.bind_some]
      split_ifs <;> simp_all <;> omega
  | shrink k =>
    cases old with
    | none => simp [advance,created,fromSlot]
    | some p =>
      have neq : x ≠ j := by simpa using fresh
      have b := valid p rfl
      simp only [advance,neq,ite_false,move,fromSlot,nextSize,Option.bind_some,Option.elim_some,
        Option.some.injEq]
      constructor
      · split
        · simp
        intro e
        obtain rfl := Option.some.inj e
        obtain ⟨h,eq⟩ := afterShrink_ok legal b (by assumption)
        exact ⟨h,eq.symm⟩
      rintro ⟨h,rfl⟩
      obtain ⟨_,ne,eq⟩ := beforeShrink_ok legal h
      rw [ite_eq_right ne,eq]

theorem fromSlot_spec (legal : Legal n c) (valid : i ∈ leaves (nextSize n c))
    {p : ℕ} (come : fromSlot n i c = some p) : p ∈ leaves n := by
  cases c with
  | keep =>
    obtain rfl := Option.some.inj come
    exact valid
  | grow =>
    simp only [nextSize,leaf_iff] at valid
    simp only [fromSlot] at come
    split_ifs at come <;> simp_all
    omega
  | replace k =>
    simp only [fromSlot] at come
    split at come
    · contradiction
    obtain rfl := Option.some.inj come
    exact valid
  | shrink k =>
    obtain rfl := Option.some.inj come
    exact (beforeShrink_ok legal valid).1

theorem edit_leaf (q : Fin Q) (j : ℕ) (h : i ∈ leaves (nextSize v.n c)) :
    (edit q j v c).nodes i =
      (fromSlot v.n i c).elim (.leaf (tag Q M j)) v.nodes := by
  cases c with
  | keep => rfl
  | grow =>
    dsimp only [edit,fromSlot]
    rw [grow_leaf _ _ h]
    split_ifs <;> rfl
  | replace k =>
    dsimp only [edit,fromSlot]
    simp only [nextSize] at h
    rw [rotate_leaf _ _ h]
    split_ifs <;> rfl
  | shrink k => exact shrink_leaf _ h

theorem advance_index (q : Fin Q) (legal : Legal v.n c)
    (idx : D1Recovery.Index (tag Q M) v.n v.nodes pos) (fresh : pos j = none) :
    let w := edit q j v c
    D1Recovery.Index (tag Q M) w.n w.nodes (fun x ↦ advance v.n j c x (pos x)) := by
  intro w x i
  have valid (p : ℕ) (e : pos x = some p) := ((idx x p).mp e).1
  change advance v.n j c x (pos x) = some i ↔ i ∈ leaves (edit q j v c).n ∧ _
  rw [advance_spec (x := x) (j := j) legal valid (fun e ↦ (congrArg pos e).trans fresh),← nextSize_eq]
  refine and_congr_right fun hi ↦ ?_
  dsimp only [w]
  rw [edit_leaf q j hi]
  cases e : fromSlot v.n i c with
  | none => simp [eq_comm]
  | some p =>
    rw [Option.elim_some,Option.elim_some,idx]
    exact and_iff_right (fromSlot_spec legal hi e)

theorem rank_unused (h : v.ok (roster g (g.inbox a.author)))
    (idx : D1Recovery.Index (tag Q M) v.n v.nodes pos) : pos g.rank = none := by
  cases e : pos g.rank with
  | none => rfl
  | some i =>
    obtain ⟨hi,atv⟩ := (idx _ _).mp e
    exact False.elim (rank_fresh _ _ (h.mem_of_leaf hi atv))

theorem find_eq (ok : v.ok s) (idx : D1Recovery.Index (tag Q M) v.n v.nodes pos) (j : ℕ) :
    Stage.find v j = (pos j).getD 0 := by
  have eq : D1Recovery.scan (tag Q M) v.n v.nodes j = pos j := by
    cases a : D1Recovery.scan (tag Q M) v.n v.nodes j with
    | some i => exact ((idx j i).mpr ((D1Recovery.scan_correct ok j i).mp a)).symm
    | none =>
      cases b : pos j with
      | none => rfl
      | some i =>
        rw [(D1Recovery.scan_correct ok j i).mpr ((idx j i).mp b)] at a
        contradiction
  rw [Stage.find,eq]

def choose (addr : Fin M → Option ℕ) (pos : ℕ → Option ℕ) :
    Variants.C1.Event (Fin M) → Change
  | .join _ => .grow
  | .grant .. => .keep
  | .update x => .replace ((pos ((addr x).getD 0)).getD 0)
  | .remove _ x => (addr x).elim .keep fun j ↦ .shrink ((pos j).getD 0)

theorem choose_eq {addr : Fin M → Option ℕ}
    (h : v.ok (roster g (g.inbox a.author)))
    (idx : D1Recovery.Index (tag Q M) v.n v.nodes pos)
    (tab : ∀ x, addr x = address g (g.inbox a.author) x) :
    choose addr pos a = action g v a := by
  cases a <;> simp [choose,action,tab,find_eq h idx,Event.author]

end BeeKEMVariants.Dynamic.D1Path
