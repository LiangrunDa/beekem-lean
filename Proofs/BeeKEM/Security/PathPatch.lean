module

public import Proofs.BeeKEM.Security.PathProjection
public import Proofs.BeeKEM.Security.RealLayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path

variable {P : Suite} {U : Type} {h : Nat}

def patch (pk : P.PK) (vs : Fin h → Version P) : Patch P :=
  ⟨if hh : 0 < h then (vs ⟨0, hh⟩).focus else pk, (List.ofFn vs).reverse⟩

variable [DecidableEq U] (t : Tree U P) (K : Keys P) (u : U) (τ : BeeKEM.Tape P)

def counts (j : Fin t.depth) : Nat := (layerPeers t u τ j.val).length

def genuine : Layers P (counts t u τ) := fun j ↦
  (((τ.key j.val, K.sk (τ.key j.val)), (layerPeers t u τ j.val).get),
    fun i ↦ τ.coins (j.val + 1) ((layerPeers t u τ j.val).get i))

def apex : Pair P := (τ.key t.depth, K.sk (τ.key t.depth))

theorem above_genuine (j : Fin t.depth) :
    above (apex t K τ) (genuine t K u τ) j = (τ.key (j.val + 1), K.sk (τ.key (j.val + 1))) := by
  unfold above
  split
  · rfl
  · rw [show j.val + 1 = t.depth by omega]
    rfl

theorem versions_genuine (j : Fin t.depth) :
    versions (apex t K τ) (genuine t K u τ) j = (RealLayer.ofPlan t K u τ j.val).version := by
  rw [versions, above_genuine]
  rfl

theorem layers_genuine (ht : t.Perfect) :
    (List.ofFn (versions (apex t K τ) (genuine t K u τ))).reverse = (t.plan K u τ).path.layers := by
  rw [List.reverse_eq_iff]
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_reverse, Tree.plan_length ht]
  intro j hj hl
  have lt : j < t.depth := by simpa using hj
  have e := RealLayer.plan_version ht K u τ lt
  rw [List.getElem?_eq_getElem hl, Option.some.injEq] at e
  rw [List.getElem_ofFn, versions_genuine]
  exact e.symm

theorem patch_genuine (ht : t.Perfect) :
    patch (P := P) (τ.key t.depth) (versions (apex t K τ) (genuine t K u τ)) =
      (t.plan K u τ).path := by
  rw [patch, layers_genuine t K u τ ht]
  have personal : (if hh : 0 < t.depth then
      (versions (apex t K τ) (genuine t K u τ) ⟨0, hh⟩).focus else τ.key t.depth) =
      (t.plan K u τ).path.personal := by
    rw [Tree.plan_personal]
    split
    · rfl
    · rw [show t.depth = 0 by omega]
  rw [personal]

end Proofs.BeeKEM.Security.Batch.Path
