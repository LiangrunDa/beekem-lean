module

public import Proofs.BeeKEMVariants.D1.Index.TreeBase

@[expose] public section

namespace BeeKEMVariants.Dynamic.RosterTree

variable {K : Type}

structure Walk (K : Type) where
  rev : List K
  more : Bool
  frames : Nat

def walk (p : K → Bool) (t : Tree K) (acc : List K) : Walk K :=
  match t with
  | .leaf => ⟨acc, true, 1⟩
  | .inner _ k _ l r =>
    let a := walk p l acc
    if a.more then
      if p k then
        let z := walk p r (k :: a.rev)
        ⟨z.rev, z.more, a.frames + z.frames + 1⟩
      else ⟨a.rev, false, a.frames + 1⟩
    else ⟨a.rev, false, a.frames + 1⟩

theorem take_append (p : K → Bool) (xs ys : List K) :
    (xs ++ ys).takeWhile p =
      if xs.all p then xs.takeWhile p ++ ys.takeWhile p else xs.takeWhile p := by
  induction xs with
  | nil => simp
  | cons k xs ih =>
    cases hit : p k <;> cases pass : xs.all p <;> simp [hit, ih, pass]

theorem walk_spec (p : K → Bool) (t : Tree K) (acc : List K) :
    (walk p t acc).rev = ((keys t).takeWhile p).reverse ++ acc ∧
      (walk p t acc).more = (keys t).all p := by
  induction t generalizing acc with
  | leaf => exact ⟨rfl, rfl⟩
  | inner n k v l r left right =>
    rw [walk, keys_node, take_append, List.all_append, List.all_cons]
    obtain ⟨lrev, lm⟩ := left acc
    cases a : (keys l).all p <;> cases b : p k <;>
      simp [lm, a, b, lrev, (right _).1, (right _).2]

theorem walk_frames (p : K → Bool) (t : Tree K) (acc : List K) :
    let out := walk p t acc
    out.frames + 2 * acc.length ≤
      2 * out.rev.length + 1 + (if out.more then 0 else height t) := by
  induction t generalizing acc with
  | leaf =>
    simp only [walk, ite_true]
    omega
  | inner n k v l r left right =>
    have a := left acc
    have z := right (k :: (walk p l acc).rev)
    dsimp only at a z
    rw [List.length_cons] at z
    rw [walk]
    dsimp only
    split
    · rename_i pass
      rw [ite_eq_left pass] at a
      split
      · dsimp only
        rw [height]
        by_cases rest : (walk p r (k :: (walk p l acc).rev)).more = true
        · rw [ite_eq_left rest] at z ⊢
          omega
        · rw [ite_eq_right rest] at z ⊢
          omega
      · simp only [Bool.false_eq_true, ite_false, height]
        omega
    · rename_i stop
      rw [ite_eq_right stop] at a
      simp only [Bool.false_eq_true, ite_false, height]
      omega

def flip (acc : List K) : List K → List K × Nat
  | [] => (acc, 1)
  | k :: tail =>
    let out := flip (k :: acc) tail
    (out.1, out.2 + 1)

theorem flip_spec (acc xs : List K) :
    flip acc xs = (xs.reverse ++ acc, xs.length + 1) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a xs ih => simp [flip, ih]

def collect (p : K → Bool) (t : Tree K) : List K × Nat :=
  let out := walk p t []
  let result := flip [] out.rev
  (result.1, out.frames + result.2)

theorem collect_eq (p : K → Bool) (t : Tree K) :
    (collect p t).1 = (keys t).takeWhile p := by
  simp [collect, flip_spec, (walk_spec p t []).1]

theorem collect_cost (p : K → Bool) {t : Tree K} (bal : t.Balanced) :
    (collect p t).2 ≤ 3 * (collect p t).1.length + levels t.size + 1 := by
  have walkCost := walk_frames p t []
  have tall := height_log bal
  dsimp only [List.length_nil] at walkCost
  simp only [collect, flip_spec, List.append_nil, List.length_reverse]
  split at walkCost <;> omega

theorem collect_all {t : Tree K} (bal : t.Balanced) :
    (collect (fun _ ↦ true) t).1 = keys t ∧
      (collect (fun _ ↦ true) t).2 ≤ 3 * t.size + 2 := by
  have cost := walk_frames (fun _ ↦ true) t []
  have done := (walk_spec (fun _ ↦ true) t []).2
  have eq : (keys t).takeWhile (fun _ ↦ true) = keys t := by
    induction keys t <;> simp_all
  have rev := (walk_spec (fun _ ↦ true) t []).1
  simp only [eq, List.append_nil] at rev
  have more : (walk (fun _ ↦ true) t []).more = true := done.trans (by simp)
  simp only [List.length_nil, more, ite_true, rev, List.length_reverse, keys_size bal] at cost
  rw [collect_eq, eq]
  simp only [collect, flip_spec, rev, List.length_reverse, keys_size bal, true_and]
  omega

end BeeKEMVariants.Dynamic.RosterTree
