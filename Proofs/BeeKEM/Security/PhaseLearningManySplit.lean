module

public import Proofs.BeeKEM.Security.PhaseLearningManyLow
public import Mathlib.Data.List.Basic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many

variable {n u r d w i : Nat} {edge : Fin n → Fin n → Bool}

def center (edge : Fin n → Fin n → Bool) (s : Vertices n) (d : Nat) : Option (Fin n) :=
  s.find? fun a ↦ decide (d ≤ (neighbors edge s a).length)

def block (edge : Fin n → Fin n → Bool) (s : Vertices n) (d : Nat) (a : Fin n) : Vertices n :=
  (neighbors edge s a).take d

def others (s g : Vertices n) : Vertices n :=
  s.filter fun x ↦ !g.contains x

variable {s g : Vertices n} {a : Fin n}

theorem center_none (miss : center edge s d = none) : Sparse edge s d := by
  intro x hx
  have low := List.find?_eq_none.mp miss x hx
  simpa using low

theorem center_mem (hit : center edge s d = some a) : a ∈ s :=
  List.mem_of_find?_eq_some hit

theorem block_size (hit : center edge s d = some a) : (block edge s d a).length = d := by
  have test := List.find?_some hit
  have high : d ≤ (neighbors edge s a).length := of_decide_eq_true test
  rw [block,List.length_take,min_eq_left high]

theorem block_sub (edge : Fin n → Fin n → Bool) (s : Vertices n) (d : Nat) (a : Fin n) :
    (block edge s d a).Sublist s :=
  (List.take_sublist _ _).trans List.filter_sublist

theorem block_neighbor {x : Fin n} (hx : x ∈ block edge s d a) : edge a x = true :=
  (List.mem_filter.mp (List.mem_of_mem_take hx)).2

theorem others_mem {x : Fin n} (hx : x ∈ s) (out : x ∉ g) : x ∈ others s g :=
  List.mem_filter.mpr ⟨hx,by simpa using out⟩

theorem remove_bound (nd : s.Nodup) (size : s.length ≤ (i+1)*d)
    (hit : center edge s d = some a) :
    (others s (block edge s d a)).length ≤ i*d := by
  let chunk := block edge s d a
  have sub := block_sub edge s d a
  have picked : chunk ⊆ s.filter chunk.contains :=
    fun _ hx ↦ List.mem_filter.mpr ⟨sub.subset hx,List.contains_iff_mem.mpr hx⟩
  have le : chunk.length ≤ (s.filter chunk.contains).length :=
    (nd.sublist sub).length_le_of_subset picked
  have total := List.length_eq_length_filter_add (l := s) chunk.contains
  have count : chunk.length = d := block_size hit
  rw [Nat.succ_mul] at size
  change (s.filter fun x ↦ !chunk.contains x).length ≤ i*d
  omega

def compress (p x : Fin (r+2)) : Fin (r+1) :=
  ⟨if x.val < p.val then x.val else x.val-1,by split <;> omega⟩

theorem compress_ne {p x y : Fin (r+2)} (hx : p ≠ x) (hy : p ≠ y) (hne : x ≠ y) :
    compress p x ≠ compress p y := by
  intro eq
  have hv := congrArg Fin.val eq
  simp only [compress] at hv
  split at hv <;> split at hv <;> omega

theorem block_colors (ok : Colorable edge s (r+2)) (hit : center edge s d = some a) :
    Colorable edge (block edge s d a) (r+1) := by
  obtain ⟨c,valid⟩ := ok
  have sub := (block_sub edge s d a).subset
  have avoids : ∀ x ∈ block edge s d a, c a ≠ c x :=
    fun x hx ↦ valid a (center_mem hit) x (sub hx) (block_neighbor hx)
  exact ⟨fun x ↦ compress (c a) (c x),fun x hx y hy e ↦
    compress_ne (avoids x hx) (avoids y hy) (valid x (sub hx) y (sub hy) e)⟩

def liftLow (i w : Nat) (c : Paint n d) : Paint n (i*w+d) :=
  Vector.ofFn fun x ↦ Fin.natAdd (i*w) (atVertex c x)

theorem liftLow_valid (i w : Nat) {c : Paint n d} (ok : Valid edge s (atVertex c)) :
    Valid edge s (atVertex (liftLow i w c)) := by
  intro x hx y hy e
  have ne := ok x hx y hy e
  simp only [atVertex,liftLow,Vector.getElem_ofFn]
  intro eq
  exact ne (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))

theorem slots (i w d : Nat) : w+(i*w+d) = (i+1)*w+d := by
  rw [Nat.succ_mul]
  omega

def join (i d : Nat) (g : Vertices n) (c : Paint n w) (t : Paint n (i*w+d)) :
    Paint n ((i+1)*w+d) :=
  Vector.ofFn fun x ↦
    Fin.cast (slots i w d) (if x ∈ g then Fin.castAdd (i*w+d) (atVertex c x)
      else Fin.natAdd w (atVertex t x))

theorem join_valid (i d : Nat) {c : Paint n w} {t : Paint n (i*w+d)}
    (left : Valid edge g (atVertex c)) (right : Valid edge (others s g) (atVertex t)) :
    Valid edge s (atVertex (join i d g c t)) := by
  intro x hx y hy e eq
  have val := congrArg Fin.val eq
  simp only [atVertex,join,Vector.getElem_ofFn,Fin.val_cast] at val
  split at val <;> split at val
  · next ix iy => exact left x ix y iy e (Fin.ext val)
  · simp only [Fin.val_castAdd,Fin.val_natAdd] at val
    omega
  · simp only [Fin.val_castAdd,Fin.val_natAdd] at val
    omega
  · next ix iy =>
    exact right x (others_mem hx ix) y (others_mem hy iy) e
      (Fin.ext (Nat.add_left_cancel val))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many
