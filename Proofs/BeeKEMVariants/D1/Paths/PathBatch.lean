module

public import Proofs.BeeKEMVariants.D1.Paths.PathLocation
public import Proofs.BeeKEMVariants.D1.Paths.PathSlots

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Path
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster

variable {Q M n i j x : ℕ} {q : Fin Q} {v : Version Q M} {c : Change}
  {pos : ℕ → Option ℕ} {s : View}

theorem move_off (hi : i ∈ leaves n) (outside : i ∉ slots n c) :
    move n i c = some i := by
  have b := leaf_iff.mp hi
  cases c with
  | keep => rfl
  | grow =>
    by_cases h : n = 0
    · omega
    simp [slots,h] at outside
    simp [move,outside]
  | replace k =>
    simp [slots] at outside
    simp [move,outside]
  | shrink k =>
    simp only [slots] at outside
    by_cases h : 2 ≤ n
    · have miss : i ≠ k ∧ i ≠ 2*n-2 ∧ i ≠ 2*n-1 := by
        split_ifs at outside <;> simp at outside <;> omega
      simp [move,afterShrink,miss]
    simp [h] at outside
    omega

def leafKey (y : Node (Symbol Q M)) : ℕ :=
  match label y with
  | .inl x => x
  | .inr _ => 0

theorem leafKey_eq (ok : v.ok s) (hi : i ∈ leaves v.n) :
    v.nodes i = .leaf (tag Q M (leafKey (v.nodes i))) := by
  obtain ⟨e,h⟩ := ok.atomic i hi
  obtain ⟨x,_,rfl⟩ := (ok.exacts _).mp ⟨_,hi,(ok.leaf_dep hi).mpr h⟩
  rw [h]
  rfl

def extra (j : ℕ) : Change → List ℕ
  | .grow | .replace _ => [j]
  | _ => []

def keys (j : ℕ) (c : Change) (ys : List (Node (Symbol Q M))) : List ℕ :=
  extra j c ++ ys.map leafKey

abbrev Batch := List (ℕ × Option ℕ)

def updates (n j : ℕ) (c : Change) (pos : ℕ → Option ℕ)
    (ys : List (Node (Symbol Q M))) : Batch :=
  (keys j c ys).map fun x ↦ (x,advance n j c x (pos x))

def atKey (pos : ℕ → Option ℕ) (xs : Batch) (x : ℕ) := (xs.lookup x).getD (pos x)

theorem atKey_map (xs : List ℕ) (f : ℕ → Option ℕ) (pos : ℕ → Option ℕ) (x : ℕ) :
    atKey pos (xs.map (fun y ↦ (y,f y))) x = if x ∈ xs then f x else pos x := by
  unfold atKey
  induction xs with
  | nil => simp
  | cons y ys ih =>
    by_cases h : x = y
    · subst y
      simp
    simp [List.lookup_cons,beq_eq_false_iff_ne.mpr h,h,ih]

theorem keys_small (v : Version Q M) (j : ℕ) (c : Change) :
    (keys j c ((slots v.n c).map v.nodes)).length ≤ 3 := by
  cases c with
  | keep | replace => simp [keys,extra,slots]
  | grow =>
    by_cases h : v.n = 0 <;> simp [keys,extra,slots,h]
  | shrink k =>
    simp only [keys,extra,slots]
    split_ifs <;> simp

theorem keys_distinct (ok : v.ok s) (legal : Legal v.n c) (fresh : j ∉ s) :
    (keys j c ((slots v.n c).map v.nodes)).Nodup := by
  have h := slots_ok legal
  have valid (i : ℕ) (mem : i ∈ slots v.n c) := leafKey_eq ok (h.2.2 i mem)
  have keep : ((slots v.n c).map (leafKey ∘ v.nodes)).Nodup := by
    apply List.Nodup.map_on _ h.1
    intro i a k b e
    change leafKey (v.nodes i) = leafKey (v.nodes k) at e
    apply ok.inj (h.2.2 i a) (h.2.2 k b)
    exact (valid i a).trans ((congrArg (fun x ↦ Node.leaf (tag Q M x)) e).trans
      (valid k b).symm)
  have ne : j ∉ (slots v.n c).map (leafKey ∘ v.nodes) := by
    intro mem
    obtain ⟨i,hm,rfl⟩ := List.mem_map.mp mem
    exact fresh (ok.mem_of_leaf (h.2.2 i hm) (valid i hm))
  rw [keys,List.map_map]
  cases c <;> simp only [extra,List.nil_append,List.cons_append,List.nodup_cons] <;>
    first | exact keep | exact ⟨ne,keep⟩

theorem advance_off (idx : D1Recovery.Index (tag Q M) v.n v.nodes pos) (fresh : pos j = none)
    (outside : x ∉ keys j c ((slots v.n c).map v.nodes)) :
    advance v.n j c x (pos x) = pos x := by
  by_cases eq : x = j
  · subst x
    cases c <;> simp [advance,created,fresh,keys,extra] at *
  simp only [advance,eq,ite_false]
  cases hit : pos x with
  | none => rfl
  | some i =>
    obtain ⟨hi,he⟩ := (idx _ _).mp hit
    apply move_off hi
    intro mem
    apply outside
    exact List.mem_append_right _ (List.mem_map.mpr
      ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,by rw [he]; rfl⟩)

theorem updates_eq (idx : D1Recovery.Index (tag Q M) v.n v.nodes pos) (fresh : pos j = none) :
    atKey pos (updates v.n j c pos ((slots v.n c).map v.nodes)) =
      fun x ↦ advance v.n j c x (pos x) := by
  funext x
  rw [updates,atKey_map]
  split
  · rfl
  exact (advance_off idx fresh (by assumption)).symm

theorem updates_index (q : Fin Q) (legal : Legal v.n c)
    (idx : D1Recovery.Index (tag Q M) v.n v.nodes pos) (fresh : pos j = none) :
    let w := edit q j v c
    D1Recovery.Index (tag Q M) w.n w.nodes
      (atKey pos (updates v.n j c pos ((slots v.n c).map v.nodes))) := by
  rw [updates_eq idx fresh]
  exact advance_index q legal idx fresh

end BeeKEMVariants.Dynamic.D1Path
