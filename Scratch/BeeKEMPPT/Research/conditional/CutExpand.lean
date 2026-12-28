import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Tactic.Ring

namespace BeeKEM.Research.CutExpand

variable {ι : Type} [DecidableEq ι]

abbrev Row (ι : Type) := List (Finset ι × Finset ι)

def alt (x : Finset ι → ℤ) : List (Finset ι) → Finset ι → ℤ
  | [], s => x s
  | m :: ms, s => alt x ms s - alt x ms (s ∪ m)

def gates : Row ι → List (Finset ι)
  | [] => [∅]
  | (a, b) :: rs => (b ∪ a) :: (gates rs).map (b ∪ ·)

def entries (x : Finset ι → ℤ) : Row ι → List (Finset ι) → Finset ι → ℤ
  | [], _, _ => 0
  | (a, b) :: rs, h, s => alt x (b :: h) s + entries x rs (a :: h) (s ∪ b)

variable (x : Finset ι → ℤ)

theorem append (l h : List (Finset ι)) (s : Finset ι) :
    alt x (l ++ h) s = alt (alt x h) l s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, alt, ih]

theorem insert (l h : List (Finset ι)) (a s : Finset ι) :
    alt x (l ++ (a :: h)) s = alt x (l ++ h) s - alt x (l ++ h) (s ∪ a) := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    simp only [List.cons_append, alt, ih]
    rw [show s ∪ b ∪ a = s ∪ a ∪ b by ac_rfl]
    ring

private theorem repeat_union (s b a : Finset ι) :
    s ∪ b ∪ a ∪ b = s ∪ b ∪ a := by
  rw [Finset.union_assoc (s ∪ b), Finset.union_comm a b,
    ← Finset.union_assoc, Finset.union_assoc s b b, Finset.union_self]

theorem lift (l : List (Finset ι)) (b s : Finset ι) :
    alt x (l.map (b ∪ ·)) s = x s - x (s ∪ b) + alt x l (s ∪ b) := by
  induction l generalizing s with
  | nil => simp [alt]
  | cons a l ih =>
    simp only [List.map_cons, alt, ih, ← Finset.union_assoc s b a, repeat_union]
    ring

theorem expand (rs : Row ι) (h : List (Finset ι)) (s : Finset ι) :
    alt x (gates rs ++ h) s = entries x rs h s := by
  induction rs generalizing h s with
  | nil => simp [gates, entries, alt]
  | cons p rs ih =>
    obtain ⟨a,b⟩ := p
    rw [gates, entries, ← ih, insert]
    simp only [List.cons_append, alt, append, lift, ← Finset.union_assoc s b a, repeat_union]
    ring

theorem split (l h : List (Finset ι)) (a b s : Finset ι) :
    alt x (l ++ ((a ∪ b) :: h)) s =
      alt x (l ++ (a :: h)) s + alt x (l ++ (b :: h)) (s ∪ a) := by
  simp only [insert, ← Finset.union_assoc s a b]
  ring

#print axioms expand
#print axioms split

end BeeKEM.Research.CutExpand
