module

public import Proofs.BeeKEM.PPT.Frontier.Fields

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {A : Type} {enc : A ↪ Word}
    {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def parentPair (root rows : Word) (j : Nat) : Word :=
  if j + 1 < len rows then left (get rows (j + 1)) else root

def changeRow (rows : Word) (i : Nat) (x : Word) : Word :=
  tab (len rows) fun j ↦ if j = i then x else get rows j

theorem parentPair_value (p : Inputs S W m q r) (z : Nat) {N H : Nat}
    (root : Batch.Pair (P z)) (v : Fin H → Batch.Pool.Local (P z) N)
    (ps : Fin N → (P z).PK) (fill : (P z).SK) (i : Fin H) :
    parentPair (pairCode S W z root) (layersCode p z v) i.val =
      pairCode S W z (Batch.Path.parent root (Batch.Pool.place fill ps v) i) := by
  unfold parentPair layersCode Batch.Path.parent
  rw [len_arr]
  split
  · rename_i lt
    rw [get_arr_of_lt _ lt, rowCode, left_pair]
    rfl
  · rfl

theorem changeRow_arr {B : Type} {H : Nat} (code : B → Word) (v : Fin H → B)
    (i : Fin H) (y : B) :
    changeRow (arr fun j ↦ code (v j)) i.val (code y) =
      arr fun j ↦ code (Function.update v i y j) := by
  rw [changeRow, len_arr]
  apply tab_eq
  intro j
  by_cases eq : j = i
  · subst j
    simp
  · have ne : j.val ≠ i.val := fun h ↦ eq (Fin.ext h)
    rw [ite_eq_right ne, get_arr, Function.update_of_ne eq]

theorem changeRow_value (p : Inputs S W m q r) (z : Nat) {N H : Nat}
    (v : Fin H → Batch.Pool.Local (P z) N) (i : Fin H) (l : Batch.Pool.Local (P z) N) :
    changeRow (layersCode p z v) i.val (rowCode p z l) =
      layersCode p z (Function.update v i l) :=
  changeRow_arr (rowCode p z) v i l

@[fun_prop] theorem parentPair_time {root rows : A → Word} {j : A → Nat}
    (hroot : ComputableInPolyTime root enc encBits) (hrows : ComputableInPolyTime rows enc encBits)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a ↦ parentPair (root a) (rows a) (j a)) enc encBits := by
  have next := unary_add' hj (.const 1)
  exact (unary_lt' next (len_time hrows)).ite_decide (left_time (get_time hrows next)) hroot

@[fun_prop] theorem changeRow_time {rows x : A → Word} {i : A → Nat}
    (hrows : ComputableInPolyTime rows enc encBits) (hi : ComputableInPolyTime i enc encUnary)
    (hx : ComputableInPolyTime x enc encBits) :
    ComputableInPolyTime (fun a ↦ changeRow (rows a) (i a) (x a)) enc encBits := by
  have base := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  exact tab_time (len_time hrows) ((j.decide_eq' (hi.comp base)).ite_decide (hx.comp base)
    (get_time (hrows.comp base) j))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
