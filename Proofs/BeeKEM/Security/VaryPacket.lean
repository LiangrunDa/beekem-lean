module

public import Proofs.BeeKEM.Security.WideExportStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Varying

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

def clip {U : Type} (I : Public.Inputs U P) : Public.Inputs U P where
  initial := I.initial
  patch u i t :=
    let a := I.patch u i t
    ⟨a.personal, (a.layers.reverse.take t.depth).reverse⟩
  compromise := I.compromise

variable {K : Keys P} {x : Draw P m q h} (hh : 0 < h) (fill : P.SK)
    (u : User m) (op : Nat) (t : Tree (User m) P)

theorem patch_eq (v : Valid K x) (perfect : t.Perfect) (height : t.depth ≤ h)
    (inPool : ∀ l < t.depth, ∀ p ∈ layerPeers t u (tape hh x (Repeated.slot q op)) l,
      p ∈ List.ofFn (prior (Repeated.slot q op) (table x))) :
    (clip (stage hh fill x 0)).patch u op t =
      (t.plan K u (tape hh x (Repeated.slot q op))).path := by
  let i := Repeated.slot q op
  let plan := t.plan K u (tape hh x i)
  have personal : plan.path.personal = table x (focus i ⟨0, hh⟩) := by
    unfold plan
    rw [Tree.plan_personal]
    simp only [tape, hh, ↓reduceDIte]
  let vs := List.ofFn fun l : Fin h ↦
    Batch.Pool.extract ((targets (table x) i u t l).map (recipient i (table x)))
      (bulk fill x 0 i l)
  have lay : (vs.take t.depth).reverse = plan.path.layers := by
    rw [List.reverse_eq_iff]
    apply List.ext_getElem
    · simp only [vs, plan, List.length_take, List.length_ofFn, List.length_reverse,
        Tree.plan_length perfect, min_eq_left height]
    intro l h₁ h₂
    have lt : l < t.depth := by
      simpa only [vs, List.length_take, List.length_ofFn, min_eq_left height] using h₁
    have eq := RealLayer.plan_version perfect K u (tape hh x i) lt
    rw [List.getElem?_eq_getElem h₂, Option.some.injEq] at eq
    unfold vs
    rw [List.getElem_take, List.getElem_ofFn, eq]
    exact extract_real hh fill i u t v ⟨l, lt.trans_le height⟩ (inPool l lt)
  change Patch.mk (table x (focus i ⟨0, hh⟩)) (vs.reverse.reverse.take t.depth).reverse =
    plan.path
  rw [List.reverse_reverse, lay, ← personal]

end Proofs.BeeKEM.Security.Live.Wide.Varying
