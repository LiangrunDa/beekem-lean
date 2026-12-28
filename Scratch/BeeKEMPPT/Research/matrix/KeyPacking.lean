import Scratch.BeeKEMPPT.Research.matrix.ScalarKeyLaw
import Scratch.BeeKEMPPT.Research.global.ScalarResponse
import Proofs.BeeKEM.PPT.Frontier.MaskBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Data.List.OfFn

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw

open IdealSecret PPT PPT.Frontier Fields Cslib Turing.MultiTapeTM ComputableInPolyTime
open Product (index index_fin part blocks cut vector headWidth width)

variable {n b a l : ℕ}

def fixed (b : ℕ) (x : Word) := List.ofFn (readBits b x)

theorem fixed_time {A : Type} {e : A ↪ Word} {b : A → ℕ} {x : A → Word}
    (hb : ComputableInPolyTime b e encUnary) (hx : ComputableInPolyTime x e encBits) :
    ComputableInPolyTime (fun z ↦ fixed (b z) (x z)) e encBits := by
  have read := readBit_time.comp
    ((hx.comp (ComputableInPolyTime.fst e encUnary)).prod (ComputableInPolyTime.snd e encUnary))
  refine (bitTab_time (f := fun z ↦ readBit (x z)) hb read).of_enc_eq fun z ↦ ?_
  exact congrArg encBits (bitTab_value (f := readBit (x z))
    (v := readBits (b z) (x z)) (fun _ ↦ rfl)).symm

theorem split_left (x : Bits (a+b)) :
    (List.ofFn x).take a = List.ofFn ((cut a b x).1) := by
  rw [List.ofFn_add]
  simp
  rfl

theorem split_right (x : Bits (a+b)) :
    (List.ofFn x).drop a = List.ofFn ((cut a b x).2) := by
  rw [List.ofFn_add]
  simp
  rfl

theorem pack_cut (x : Bits a) (y : Bits b) :
    List.ofFn ((cut a b).symm (x,y)) = List.ofFn x ++ List.ofFn y := by
  let t := (cut a b).symm (x,y)
  have eq := List.take_append_drop a (List.ofFn t)
  rw [split_left, split_right] at eq
  simpa only [t, Equiv.apply_symm_apply] using eq.symm

theorem pack_vector (x : Tail n b) :
    List.ofFn ((vector n b).symm x) = (List.ofFn fun i ↦ List.ofFn (x i)).flatten := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h := congrFun (congrFun ((vector n b).apply_symm_apply x) i) j
  refine Eq.trans ?_ h
  change (vector n b).symm x _ = (vector n b).symm x (finProdFinEquiv (i,j))
  apply congrArg ((vector n b).symm x)
  ext
  simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]

theorem pack_blocks (v : Block n b) :
    List.ofFn ((blocks n b).symm v) =
      (List.ofFn v.1.1 ++ (List.ofFn fun i ↦ List.ofFn (v.1.2 i)).flatten) ++
        (List.ofFn fun i ↦ List.ofFn (v.2 i)).flatten := by
  change List.ofFn ((cut (headWidth n b) (n*b)).symm
    ((cut b (n*b)).symm (v.1.1, (vector n b).symm v.1.2), (vector n b).symm v.2)) = _
  rw [pack_cut, pack_cut, pack_vector, pack_vector]

theorem part_tail (x : Bits (width n b)) (i : Fin n) :
    part b (n+1+i.val) (List.ofFn x) = List.ofFn ((blocks n b x).2 i) := by
  have h := Nat.mul_le_mul_right b i.isLt
  rw [Nat.succ_mul] at h
  unfold part
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn, min_eq_left_iff]
    rw [Product.width, Product.headWidth_eq, Nat.add_mul (n+1) i.val b]
    omega
  intro j hj hj'
  rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
  change x _ = x (Fin.natAdd (headWidth n b) (finProdFinEquiv (i, ⟨j,_⟩)))
  apply congrArg x
  apply Fin.ext
  simp only [Fin.val_natAdd, finProdFinEquiv_apply_val, Product.headWidth_eq, Nat.add_mul]
  rw [Nat.mul_comm b i.val]
  omega

theorem xor_word (x y : Bits b) :
    (List.ofFn x).zipWith Bool.xor (List.ofFn y) = List.ofFn (add x y) := by
  apply List.ext_getElem
  · simp
  intro i hi hi'
  simp [List.getElem_zipWith, add]

def joinWords (n : ℕ) (f : ℕ → Word) : Word := ((List.range n).map f).flatten

theorem joinWords_time {A : Type} {e : A ↪ Word} {n : A → ℕ} {f : A → ℕ → Word}
    (hn : ComputableInPolyTime n e encUnary)
    (hf : ComputableInPolyTime (fun p : A × ℕ ↦ f p.1 p.2) (encProd e encUnary) encBits) :
    ComputableInPolyTime (fun a ↦ joinWords (n a) (f a)) e encBits :=
  bitsFlatten (mapWith hf id' (unary_range' hn))

theorem joinWords_value {f : ℕ → Word} {v : Fin n → Word}
    (ok : ∀ i : Fin n, f i.val = v i) :
    joinWords n f = (List.ofFn v).flatten := by
  apply congrArg List.flatten
  exact (encList encBits).injective (tab_eq ok)

theorem idx_eq (i j : Addresses n) : index i = index j ↔ i = j := by
  cases i <;> cases j <;> simp [index, Fin.ext_iff]

def leftIndex (n k : ℕ) := if k ≤ n then k else k - n
def rightIndex (n k : ℕ) := if k ≤ n then k else 0

theorem left_value (k : Slot n) : leftIndex n k.val = index (edge k).1 := by
  unfold leftIndex edge
  split_ifs <;> simp only [index] <;> omega

theorem right_value (k : Slot n) : rightIndex n k.val = index (edge k).2 := by
  unfold rightIndex edge
  split_ifs <;> simp only [index] <;> omega

end Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw
