module

public import Proofs.BeeKEMVariants.D1.Index.TreeBase
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace BeeKEMVariants.Dynamic.RosterTree.Links

variable {K I : Type}

abbrev Table (K I : Type) := I → Option K

def Follows (slot : K → I) (f : Table K I) (prev : I) : List K → Prop
  | [] => f prev = none
  | x :: xs => f prev = some x ∧ Follows slot f (slot x) xs

def Unique (slot : K → I) (prev : I) (xs : List K) := (prev :: xs.map slot).Nodup

variable {slot : K → I} {f g : Table K I} {prev curr : I} {xs : List K} {k : K}

theorem Follows.move (path : Follows slot f prev xs)
    (head : g curr = f prev) (same : ∀ i ∈ xs.map slot, g i = f i) :
    Follows slot g curr xs := by
  induction xs generalizing prev curr with
  | nil => exact head.trans path
  | cons x xs ih =>
    rw [List.map_cons] at same
    exact ⟨head.trans path.1, ih path.2 (same _ (List.mem_cons_self ..))
      (fun i hi ↦ same _ (List.mem_cons_of_mem _ hi))⟩

theorem Unique.tail (h : Unique slot prev (k :: xs)) : Unique slot (slot k) xs :=
  (List.nodup_cons.mp h).2

theorem Unique.fresh (h : Unique slot prev xs) : prev ∉ xs.map slot :=
  (List.nodup_cons.mp h).1

theorem Unique.ne (h : Unique slot prev (k :: xs)) : prev ≠ slot k := by
  intro eq
  exact h.fresh (List.mem_cons.mpr (.inl eq))

section Store

variable [DecidableEq I]

def wire (slot : K → I) (f : Table K I) (prev : I) : List K → Table K I × Nat
  | [] => (Function.update f prev none, 1)
  | k :: xs =>
    let out := wire slot (Function.update f prev (some k)) (slot k) xs
    (out.1, out.2 + 1)

theorem wire_bound (slot : K → I) (f : Table K I) (prev : I) (xs : List K) :
    (wire slot f prev xs).2 = xs.length + 1 ∧
    ∀ i ∉ prev :: xs.map slot, (wire slot f prev xs).1 i = f i := by
  induction xs generalizing prev f with
  | nil =>
    refine ⟨rfl, fun i h ↦ ?_⟩
    exact Function.update_of_ne (by simpa using h) _ _
  | cons k xs ih =>
    obtain ⟨cost, same⟩ := ih (Function.update f prev (some k)) (slot k)
    simp only [wire, cost, List.length_cons, List.map_cons, true_and]
    intro i hi
    rw [same i (fun h ↦ hi (List.mem_cons_of_mem _ h))]
    exact Function.update_of_ne (fun eq ↦ hi (List.mem_cons.mpr (.inl eq))) _ _

theorem wire_path (h : Unique slot prev xs) (f : Table K I) :
    Follows slot (wire slot f prev xs).1 prev xs := by
  induction xs generalizing prev f with
  | nil => exact Function.update_self _ _ _
  | cons k xs ih =>
    rw [wire]
    refine ⟨?_, ih h.tail _⟩
    exact ((wire_bound slot (Function.update f prev (some k)) (slot k) xs).2 prev h.fresh).trans
      (Function.update_self _ _ _)

def linkIn (slot : K → I) (f : Table K I) (prev : I) (k : K) : Table K I :=
  Function.update (Function.update f (slot k) (f prev)) prev (some k)

def unlink (slot : K → I) (f : Table K I) (prev : I) (k : K) : Table K I :=
  Function.update f prev (f (slot k))

theorem linkIn_path (path : Follows slot f prev xs) (ok : Unique slot prev (k :: xs)) :
    Follows slot (linkIn slot f prev k) prev (k :: xs) := by
  refine ⟨Function.update_self _ _ _, path.move ?_ ?_⟩
  · unfold linkIn
    rw [Function.update_of_ne ok.ne.symm, Function.update_self]
  · intro i hi
    have neq : i ≠ prev := fun eq ↦ ok.fresh (List.mem_cons_of_mem _ (eq ▸ hi))
    have diff : i ≠ slot k := fun eq ↦ ok.tail.fresh (eq ▸ hi)
    rw [linkIn, Function.update_of_ne neq, Function.update_of_ne diff]

theorem unlink_path (path : Follows slot f prev (k :: xs))
    (ok : Unique slot prev (k :: xs)) : Follows slot (unlink slot f prev k) prev xs := by
  refine path.2.move (Function.update_self _ _ _) ?_
  intro i hi
  have neq : i ≠ prev := fun eq ↦ ok.fresh (List.mem_cons_of_mem _ (eq ▸ hi))
  exact Function.update_of_ne neq _ _

end Store

def read (slot : K → I) (p : K → Bool) (f : Table K I) (prev : I) : Nat → List K × Nat
  | 0 => ([], 0)
  | fuel + 1 =>
    match f prev with
    | none => ([], 1)
    | some x =>
      if p x then
        let out := read slot p f (slot x) fuel
        (x :: out.1, out.2 + 1)
      else ([], 1)

theorem read_path (path : Follows slot f prev xs) (p : K → Bool) {fuel : Nat}
    (room : xs.length < fuel) :
    read slot p f prev fuel = (xs.takeWhile p, (xs.takeWhile p).length + 1) := by
  induction xs generalizing prev fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      change f prev = none at path
      rw [read, path]
      rfl
  | cons x xs ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [read, path.1, List.takeWhile_cons]
      have next := ih path.2 (fuel := fuel) (by rw [List.length_cons] at room; omega)
      cases pass : p x <;> simp [pass, next]

end BeeKEMVariants.Dynamic.RosterTree.Links
