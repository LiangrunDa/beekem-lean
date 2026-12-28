module

public import Proofs.BeeKEMVariants.D1.Stage.Book
public import Proofs.BeeKEMVariants.D1.Protocol.LogicWallet
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

namespace BeeKEMVariants.Dynamic.Flat
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word} {Q M n i j : Nat} {q : Fin Q}

def width (m : Nat) := 2*m + 2

def leaf (j : Nat) := pair [] (unaryWord j)

def parent (k : Nat) := pair (unaryWord 1) (unaryWord k)

def symbol : Birth.Symbol Q M → Word
  | .inl j => leaf j
  | .inr k => parent k.val

def ref : Heap.Node (Birth.Symbol Q M) → Word
  | .leaf a | .fork a _ _ => symbol a

def pos (m c i : Nat) := parent (c*(m+1)+(m-i))

theorem ref_leaf (Q M j : Nat) : ref (.leaf (Birth.tag Q M j)) = leaf j := rfl

theorem ref_birth (q : Fin Q) (M i : Nat) (l r : Heap.Node (Birth.Symbol Q M)) :
    ref (.fork (Birth.names M q i) l r) = pos M q.val i := by
  change parent (Birth.parent M q i).val = _
  rw [Birth.parent, Birth.slot_val]
  rfl

def pack (n : Nat) (cells changes : Word) := pair (unaryWord n) (pair cells changes)
def count (w : Word) := (left w).length
def cells (w : Word) := left (right w)
def dirty (w : Word) := right (right w)
def read (w : Word) (i : Nat) := Fields.get (cells w) i

def encode (v : Stage.Version Q M) : Word :=
  pack v.n (tab (width M) (fun i ↦ ref (v.nodes i))) (viewCode v.dirty)

@[simp] theorem count_encode (v : Stage.Version Q M) : count (encode v) = v.n := by
  rw [count, encode, pack, left_pair, unaryWord_length]

theorem dirty_encode (v : Stage.Version Q M) : dirty (encode v) = viewCode v.dirty := by
  rw [dirty, encode, pack, right_pair, right_pair]

theorem read_encode (v : Stage.Version Q M) (h : i < width M) :
    read (encode v) i = ref (v.nodes i) := by
  rw [read, cells, encode, pack, right_pair, left_pair, get_tab h]

theorem tab_ext {f g : Nat → Word} (same : ∀ i < n, f i = g i) :
    tab n f = tab n g :=
  congrArg (encList encBits) (List.map_congr_left fun i hi ↦ same i (List.mem_range.mp hi))

theorem ref_build (q : Fin Q) (base : Heap.Layout (Birth.Symbol Q M))
    (D : Finset Nat) (h : D ⊆ Heap.parents n) (i : Nat) :
    ref (Heap.build n base D (Birth.names M q) i) =
      if i ∈ D then pos M q.val i else ref (base i) := by
  by_cases hi : i ∈ D
  · obtain ⟨a,b⟩ := Finset.mem_Ico.mp (h hi)
    rw [Heap.build, dite_eq_left ⟨a,b,hi⟩, ref_birth, ite_eq_left hi]
  rw [Heap.build_old _ hi, ite_eq_right hi]

variable {x y w : A → Word} {m c k : A → Nat}

@[fun_prop] theorem width_time (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun z ↦ width (m z)) enc encUnary := by
  unfold width
  fun_prop

@[fun_prop] theorem leaf_time (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun z ↦ leaf (k z)) enc encBits := by
  unfold leaf
  fun_prop

@[fun_prop] theorem pos_time (hm : ComputableInPolyTime m enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun z ↦ pos (m z) (c z) (k z)) enc encBits := by
  unfold pos parent
  fun_prop

@[fun_prop] theorem pack_time (hk : ComputableInPolyTime k enc encUnary)
    (hx : ComputableInPolyTime x enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun z ↦ pack (k z) (x z) (y z)) enc encBits := by
  unfold pack
  fun_prop

@[fun_prop] theorem count_time (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun z ↦ count (w z)) enc encUnary := by
  unfold count
  fun_prop

@[fun_prop] theorem dirty_time (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun z ↦ dirty (w z)) enc encBits := by
  unfold dirty
  fun_prop

@[fun_prop] theorem read_time (hw : ComputableInPolyTime w enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun z ↦ read (w z) (k z)) enc encBits := by
  unfold read cells
  fun_prop

end BeeKEMVariants.Dynamic.Flat
