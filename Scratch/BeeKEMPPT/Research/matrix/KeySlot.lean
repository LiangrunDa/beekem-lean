import Scratch.BeeKEMPPT.Research.matrix.KeyPacking

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw

open IdealSecret PPT PPT.Frontier Fields Cslib Turing.MultiTapeTM ComputableInPolyTime
open Product (index index_fin part blocks headWidth part_head part_tape tapes)

variable {n l b : ℕ}

def headWord (b k : ℕ) (u : Word) (t : ℕ → ℕ → Word) (i : ℕ) :=
  if i < k then part b i u else t i i

def tailWord (n b k : ℕ) (u : Word) (t : ℕ → ℕ → Word) (j : ℕ) :=
  (t 0 (j+1)).zipWith Bool.xor (if n+1+j < k then part b (n+1+j) u else t (j+1) 0)

def packWords (n b k : ℕ) (u : Word) (t : ℕ → ℕ → Word) : Word :=
  (headWord b k u t 0 ++ joinWords n (fun j ↦ headWord b k u t (j+1))) ++
    joinWords n (tailWord n b k u t)

theorem packWords_value (k : ℕ) (u : Bits (Product.width n b)) (t : ℕ → ℕ → Word)
    (v : Table n b) (ok : ∀ i j, t (index i) (index j) = List.ofFn (v i j)) :
    packWords n b k (List.ofFn u) t =
      List.ofFn ((blocks n b).symm (prior k (blocks n b u) v)) := by
  rw [pack_blocks]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ (joinWords_value ?_)) (joinWords_value ?_)
  · change headWord b k (List.ofFn u) t (index (none : Addresses n)) = _
    rw [headWord, part_head, ok]
    simp only [index, prior, getHead]
    rw [apply_ite List.ofFn]
    rfl
  · intro j
    change headWord b k (List.ofFn u) t (index (some j)) = _
    rw [headWord, part_head, ok]
    simp only [index, prior, getHead]
    rw [apply_ite List.ofFn]
    rfl
  · intro j
    have h₁ := ok none (some j)
    have h₂ := ok (some j) none
    simp only [index] at h₁ h₂
    rw [tailWord, h₁, h₂, part_tail]
    simp only [prior]
    split <;> exact xor_word _ _

def localRow (C : Local) (z l : ℕ) (r : Word) (i : ℕ) := C.pair (z, part l i r)

def exposed (C : Local) (z l : ℕ) (r x : Word) (s i : ℕ) : Word :=
  if i = s then x else (localRow C z l r i).1

theorem exposed_value (C : Local) (z : ℕ) (r : Bits (headWidth n l)) (x : Word)
    (s i : Addresses n) :
    exposed C z l (List.ofFn r) x (index s) (index i) =
      Function.update (fun j ↦ (C.pair (z, List.ofFn (tapes n l r j))).1) s x i := by
  by_cases h : i = s
  · simp [exposed, h]
  · simp only [exposed, idx_eq, ite_eq_right h, localRow, part_tape, Function.update_of_ne h]

theorem exposed_array (C : Local) (z : ℕ) (r : Bits (headWidth n l)) (x : Word)
    (s : Addresses n) :
    tab (n+1) (exposed C z l (List.ofFn r) x (index s)) =
      array (Function.update (fun j ↦ (C.pair (z, List.ofFn (tapes n l r j))).1) s x) := by
  unfold array
  refine tab_eq fun i ↦ ?_
  simpa only [index_fin] using exposed_value C z r x s (finSuccEquiv n i)

def cellWord (C : Local) (z l b : ℕ) (w f a : Word) (r c i j : ℕ) : Word :=
  let q := unpair w
  let x := unpair q.1
  fixed b (if i = r then
      if j = c then q.2
      else C.share (z, exposed C z l a x.2 r i, (localRow C z l f j).2)
    else C.share (z, exposed C z l f x.1 c j, (localRow C z l a i).2))

def slotWords (C : Local) (z n l b k : ℕ) (w f a u : Word) : Word :=
  let x := unpair (unpair w).1
  let r := leftIndex n k
  let c := rightIndex n k
  let f' := tab (n+1) (exposed C z l f x.1 c)
  let a' := tab (n+1) (exposed C z l a x.2 r)
  frame (frame (f',a'), packWords n b k u (cellWord C z l b w f a r c))

theorem slotWords_value (C : Local) (z : ℕ) (w : Word) (k : Slot n) (p : LocalTapes n l b) :
    slotWords C z n l b k.val w (List.ofFn p.1.1) (List.ofFn p.1.2) (List.ofFn p.2) =
      wordSlot C z n l b w k p := by
  simp only [slotWords, left_value, right_value, exposed_array, wordSlot]
  apply congrArg (fun v ↦ frame (_, v))
  refine packWords_value _ _ _ _ fun i j ↦ ?_
  simp only [cellWord, idx_eq, exposed_value, localRow, part_tape]
  split_ifs <;> rfl

end Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw
