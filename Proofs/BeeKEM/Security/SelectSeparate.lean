module

public import Proofs.BeeKEM.Security.SelectEngine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Public.Layer
open Plain (clip width slot_eq read)

variable (M : Mask m q) (hh : 0 < h) (fill : P.SK) (j : Slot q) (side : Draw P m q h)
    (pool : Index m q h → P.PK) {vs us : Fin h → Version P}

theorem patch_same (foc : ∀ r, (vs r).focus = (us r).focus)
    (p : Public.Root (User m) P)
    (eq : Repeated.slot q p.op = j → ∀ r : Fin h, r.val < width q h p.op p.tree.depth →
      vs r = us r) :
    (clip q h (render M hh fill j pool side vs)).patch p.author p.op p.tree =
    (clip q h (render M hh fill j pool side us)).patch p.author p.op p.tree := by
  simp only [clip, render, machine, rebuild_same M side pool foc]
  by_cases same : Repeated.slot q p.op = j
  · simp only [same, ↓reduceIte, packet, List.reverse_reverse]
    congr 2
    apply List.ext_getElem
    · simp
    intro k h₁ h₂
    have lt : k < width q h p.op p.tree.depth := by
      simp only [List.length_take, List.length_ofFn] at h₁
      omega
    rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    rw [eq same _ lt]
  · simp only [same, ↓reduceIte]

variable (g : MapKey P n) (a : Plain.Grid n q h) {d₁ d₂ : Fin h → Bits n}

theorem separated (pad : Bits n) (bk : Book P) (l : Fin h)
    (foc : ∀ r, (vs r).focus = (us r).focus)
    (before : ∀ r : Fin h, r < l → vs r = us r) (except : ∀ r, r ≠ l → d₁ r = d₂ r) :
    Separated
      (expose fill bk (clip q h (render M hh fill j pool side vs)))
      (expose fill bk (clip q h (render M hh fill j pool side us)))
      (read hh pad (blend g M side a j d₁)) (read hh pad (blend g M side a j d₂)) (j.val+1) := by
  constructor
  · simp only [expose, clip, render, machine, rebuild_same M side pool foc]
  · rfl
  · intro p away
    unfold Plain.read blend
    split
    · rename_i ok
      have ne : Repeated.slot q p.op ≠ j := fun h ↦ away (slot_eq ok h)
      rw [Function.update_of_ne ne, Function.update_of_ne ne]
    · rfl
  · intro p away
    apply patch_same M hh fill j side pool foc p
    intro same r lt
    unfold width at lt
    split at lt
    · rename_i ok
      exact (away (slot_eq ⟨ok.1,ok.2.1⟩ same)).elim
    · exact (Nat.not_lt_zero _ lt).elim
  · intro p _
    by_cases short : width q h p.op p.tree.depth ≤ l.val
    · exact .inr (patch_same M hh fill j side pool foc p (fun _ r lt ↦ before r (lt.trans_le short)))
    left
    unfold width at short
    split at short
    · rename_i ok
      have ne : FlexEnd.level hh p ≠ l := by
        intro same
        rw [← same, FlexEnd.level_eq hh p ok.2.2] at short
        exact short le_rfl
      unfold Plain.read blend
      rw [ite_eq_left ⟨ok.1,ok.2.1⟩, ite_eq_left ⟨ok.1,ok.2.1⟩]
      by_cases same : Repeated.slot q p.op = j
      · rw [same, Function.update_self, Function.update_self, except _ ne]
      · rw [Function.update_of_ne same, Function.update_of_ne same]
    · exact (short (Nat.zero_le _)).elim

end Proofs.BeeKEM.Security.Live.Wide.Select
