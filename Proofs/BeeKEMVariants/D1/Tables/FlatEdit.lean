module

public import Proofs.BeeKEMVariants.D1.Tables.FlatPath

@[expose] public section

namespace BeeKEMVariants.Dynamic.Flat
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word} {Q M n i j : Nat} {q : Fin Q}

def change : Stage.Change → Word
  | .keep => pair (unaryWord 0) (unaryWord 0)
  | .grow => pair (unaryWord 1) (unaryWord 0)
  | .replace i => pair (unaryWord 2) (unaryWord i)
  | .shrink i => pair (unaryWord 3) (unaryWord i)

def op (d : Word) := (left d).length
def slot (d : Word) := (right d).length

def newCount (n : Nat) (d : Word) :=
  if op d = 1 then n+1 else if op d = 3 then n-1 else n

def repair (n : Nat) (d : Word) (i : Nat) : Bool :=
  if op d = 1 then above (2*n+1) i
  else if op d = 2 then above (slot d) i
  else if op d = 3 then
    (above (slot d) i || above (n-1) i) && decide (1 ≤ i) && decide (i < n-1)
  else false

def swapped (w : Word) (v i : Nat) : Word :=
  if i = v then read w (2*count w-1) else read w i

def base (j : Nat) (w d : Word) (i : Nat) : Word :=
  let n := count w
  if op d = 1 then
    if i = 2*n+1 then leaf j else if i = 2*n then read w n else read w i
  else if op d = 2 then
    if i = slot d then leaf j else read w i
  else if op d = 3 then
    if i = n-1 then swapped w (slot d) (2*n-2) else swapped w (slot d) i
  else read w i

def construct (m c n : Nat) (test : Nat → Bool) (raw : Nat → Word) : Word :=
  pack n (tab (width m) fun i ↦ if test i then pos m c i else raw i) (mask n test)

def edit (m c j : Nat) (w d : Word) : Word :=
  construct m c (newCount (count w) d) (repair (count w) d) (base j w d)

variable {v : Stage.Version Q M} {d : Stage.Change}

theorem newCount_value (q : Fin Q) (j : Nat) (v : Stage.Version Q M) (d : Stage.Change) :
    newCount (count (encode v)) (change d) = (Stage.edit q j v d).n := by
  cases d <;> simp [newCount, Stage.edit, change, op, left_pair, unaryWord_length]

theorem repair_iff (q : Fin Q) (j : Nat) (v : Stage.Version Q M) (d : Stage.Change)
    (i : Nat) :
    repair (count (encode v)) (change d) i = true ↔ i ∈ (Stage.edit q j v d).dirty := by
  cases d <;> simp [repair, Stage.edit, change, op, slot, left_pair, right_pair,
    unaryWord_length, above_iff, Heap.addPath, Heap.removePath, Heap.parents, and_assoc]

theorem swapped_value (bound : v.n ≤ M) (k : Nat) (h : i < width M) :
    swapped (encode v) k i =
      ref (Function.update v.nodes k (v.nodes (2*v.n-1)) i) := by
  rw [swapped, count_encode, read_encode _ h,
    read_encode _ (show 2*v.n-1 < width M by unfold width; omega)]
  by_cases eq : i = k
  · subst i
    rw [Function.update_self, ite_eq_left rfl]
  rw [Function.update_of_ne eq, ite_eq_right eq]

theorem construct_value {test : Nat → Bool} {raw : Nat → Word}
    {lay : Heap.Layout (Birth.Symbol Q M)} {D : Finset Nat}
    (sub : D ⊆ Heap.parents n)
    (good : ∀ i, test i = true ↔ i ∈ D)
    (equal : ∀ i < width M, raw i = ref (lay i)) :
    construct M q.val n test raw =
      encode (Q := Q) (M := M) ⟨n, Heap.build n lay D (Birth.names M q), D⟩ := by
  simp only [construct, encode, mask_value sub good]
  congr 1
  apply tab_ext
  intro i hi
  rw [ref_build _ _ _ sub, equal _ hi]
  simp only [good]

theorem edit_value (q : Fin Q) (j : Nat) (bound : v.n ≤ M) (legal : Stage.Legal v.n d) :
    edit M q.val j (encode v) (change d) = encode (Stage.edit q j v d) := by
  have sub := (Stage.edit_cost (j := j) q legal).1
  rw [edit, newCount_value q j v d]
  cases d with
  | keep =>
    rw [construct, mask_value sub (repair_iff q j v .keep)]
    conv_rhs => unfold encode
    congr 1
    apply tab_ext
    intro i hi
    simp [repair, base, op, change, left_pair, unaryWord_length, read_encode _ hi, Stage.edit]
  | grow =>
    apply construct_value sub (repair_iff q j v .grow)
    intro i hi
    have old : v.n < width M := by unfold width; omega
    simp only [base, op, change, left_pair, unaryWord_length, count_encode,
      Heap.growBase, read_encode _ hi, read_encode _ old, ↓reduceIte]
    split
    · rename_i eq
      rw [eq, Function.update_self, ref_leaf]
    · rename_i ne
      rw [Function.update_of_ne ne]
      split
      · rename_i eq
        rw [eq, Function.update_self]
      rename_i miss
      rw [Function.update_of_ne miss]
  | replace k =>
    apply construct_value sub (repair_iff q j v (.replace k))
    intro i hi
    simp [base, op, slot, change, left_pair, right_pair, unaryWord_length, read_encode _ hi]
    split
    · rename_i eq
      rw [eq, Function.update_self, ref_leaf]
    rename_i miss
    rw [Function.update_of_ne miss]
  | shrink k =>
    apply construct_value sub (repair_iff q j v (.shrink k))
    intro i hi
    have old : 2*v.n-2 < width M := by unfold width; omega
    simp [base, op, slot, change, left_pair, right_pair, unaryWord_length,
      Heap.shrinkBase, swapped_value bound _ hi, swapped_value bound _ old]
    split
    · rename_i eq
      rw [eq, Function.update_self]
    rename_i miss
    rw [Function.update_of_ne miss]

variable {w d' : A → Word} {j' m c n' v' k : A → Nat}

@[fun_prop] theorem op_time
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun z ↦ op (w z)) enc encUnary := by
  unfold op
  fun_prop

@[fun_prop] theorem slot_time
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun z ↦ slot (w z)) enc encUnary := by
  unfold slot
  fun_prop

@[fun_prop] theorem newCount_time
    (hn' : ComputableInPolyTime n' enc encUnary)
    (hd' : ComputableInPolyTime d' enc encBits) :
    ComputableInPolyTime (fun z ↦ newCount (n' z) (d' z)) enc encUnary := by
  unfold newCount
  fun_prop

@[fun_prop] theorem repair_time
    (hn' : ComputableInPolyTime n' enc encUnary)
    (hd' : ComputableInPolyTime d' enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun z ↦ repair (n' z) (d' z) (k z)) enc encBool := by
  unfold repair
  fun_prop

@[fun_prop] theorem swapped_time
    (hw : ComputableInPolyTime w enc encBits)
    (hv' : ComputableInPolyTime v' enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun z ↦ swapped (w z) (v' z) (k z)) enc encBits := by
  unfold swapped
  fun_prop

@[fun_prop] theorem base_time
    (hj' : ComputableInPolyTime j' enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hd' : ComputableInPolyTime d' enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun z ↦ base (j' z) (w z) (d' z) (k z)) enc encBits := by
  unfold base
  fun_prop

@[fun_prop] theorem construct_time {test : A → Nat → Bool} {raw : A → Nat → Word}
    (hm : ComputableInPolyTime m enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary)
    (hn : ComputableInPolyTime n' enc encUnary)
    (ht : ComputableInPolyTime (fun p : A × Nat ↦ test p.1 p.2) (encProd enc encUnary) encBool)
    (hr : ComputableInPolyTime (fun p : A × Nat ↦ raw p.1 p.2) (encProd enc encUnary) encBits) :
    ComputableInPolyTime (fun z ↦ construct (m z) (c z) (n' z) (test z) (raw z))
      enc encBits := by
  have a := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  exact pack_time hn (tab_time (width_time hm)
    (ht.ite (pos_time (hm.comp a) (hc.comp a) i) hr)) (mask_time hn ht)

@[fun_prop] theorem edit_time
    (hm : ComputableInPolyTime m enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary)
    (hj' : ComputableInPolyTime j' enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hd' : ComputableInPolyTime d' enc encBits) :
    ComputableInPolyTime (fun z ↦ edit (m z) (c z) (j' z) (w z) (d' z)) enc encBits := by
  have a := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  exact construct_time hm hc (newCount_time (count_time hw) hd')
    (repair_time (count_time (hw.comp a)) (hd'.comp a) i)
    (base_time (hj'.comp a) (hw.comp a) (hd'.comp a) i)

end BeeKEMVariants.Dynamic.Flat
