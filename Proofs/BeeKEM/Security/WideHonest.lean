module

public import Proofs.BeeKEM.Security.WideMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {K : Keys P} {x : Draw P m q h} (hh : 0 < h) (fill : P.SK)
    (i : Slot q) (u : User m) (t : Tree (User m) P)

theorem targets_eq (x : Draw P m q h) (l : Fin h) :
    targets (table x) i u t l = layerPeers t u (tape hh x i) l.val := by
  simp [targets, layerPeers, tape, dummyAt]

theorem parent_key (v : Valid K x) (l : Fin h) :
    parentAt (root x i) (cells (table x) x i) l =
      ((tape hh x i).key (l.val+1), K.sk ((tape hh x i).key (l.val+1))) := by
  by_cases lt : l.val+1 < h
  · simp only [parentAt, lt, ↓reduceDIte, tape, cells, table, v.1]
  · simp only [parentAt, lt, ↓reduceDIte, tape, v.2]

theorem extract_real (v : Valid K x) (l : Fin h)
    (inPool : ∀ p ∈ layerPeers t u (tape hh x i) l.val, p ∈ List.ofFn (prior i (table x))) :
    Batch.Pool.extract ((targets (table x) i u t l).map (recipient i (table x)))
      (bulk fill x 0 i l) = (RealLayer.ofPlan t K u (tape hh x i) l.val).version := by
  rw [targets_eq hh, bulk, extract_emit, parent_key hh i v, RealLayer.version_wrap]
  simp only [Nat.not_lt_zero, ↓reduceIte, RealLayer.ofPlan, Version.wrap,
    List.map_map, Function.comp_def, ciphertext, parent_key hh i v]
  simp only [cells, tape, l.isLt, ↓reduceDIte, Nat.add_sub_cancel, table, v.1]
  congr 1
  apply List.map_congr_left
  intro p hp
  have eq := recipient_eq i (table x) (inPool p hp)
  rw [eq]

theorem packet_honest (v : Valid K x) (perfect : t.Perfect) (height : t.depth = h)
    (inPool : ∀ l < h, ∀ p ∈ layerPeers t u (tape hh x i) l, p ∈ List.ofFn (prior i (table x))) :
    packet hh (table x) i (bulk fill x 0 i) u t = (t.plan K u (tape hh x i)).path := by
  have personal : (t.plan K u (tape hh x i)).path.personal = table x (focus i ⟨0, hh⟩) := by
    rw [Tree.plan_personal]
    simp only [tape, hh, ↓reduceDIte]
  have lay : (List.ofFn fun l : Fin h ↦
      Batch.Pool.extract ((targets (table x) i u t l).map (recipient i (table x)))
        (bulk fill x 0 i l)).reverse = (t.plan K u (tape hh x i)).path.layers := by
    rw [List.reverse_eq_iff]
    apply List.ext_getElem
    · rw [List.length_ofFn, List.length_reverse, Tree.plan_length perfect, height]
    intro l h₁ h₂
    have lt : l < h := by simpa using h₁
    have eq := RealLayer.plan_version perfect K u (tape hh x i) (show l < t.depth by omega)
    rw [List.getElem?_eq_getElem h₂, Option.some.injEq] at eq
    rw [List.getElem_ofFn, eq]
    exact extract_real hh fill i u t v ⟨l, lt⟩ (inPool l lt)
  rw [packet, lay, ← personal]

end Proofs.BeeKEM.Security.Live.Wide
