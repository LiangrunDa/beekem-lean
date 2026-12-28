module

public import Proofs.BeeKEM.Security.RawSeparate
public import Proofs.BeeKEM.Security.PlainSample
public import Proofs.BeeKEM.Security.LaterBook

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Plain

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Public.Layer

def width (q h op d : Nat) := if 0 < op ∧ op ≤ q+1 ∧ d < h then d else 0

def clip (q h : Nat) {U : Type} (I : Public.Inputs U P) : Public.Inputs U P where
  initial := I.initial
  patch u op t :=
    let a := I.patch u op t
    ⟨a.personal, (a.layers.reverse.take (width q h op t.depth)).reverse⟩
  compromise := I.compromise

def read {U : Type} (hh : 0 < h) (pad : Bits n) (a : Grid n q h) (p : Public.Root U P) :=
  if 0 < p.op ∧ p.op ≤ q+1 then a (Repeated.slot q p.op) (FlexEnd.level hh p) else pad

theorem slot_eq {op : Nat} {i : Slot q} (ok : 0 < op ∧ op ≤ q+1)
    (same : Repeated.slot q op = i) : op = i.val+1 := by
  have pos := Repeated.slot_val (q := q) ok.2
  rw [same] at pos
  omega

theorem rebuild_same {j : Slot q} (side : Draw P m q h) (pool : Index m q h → P.PK)
    {vs us : Fin h → Version P} (foc : ∀ r, (vs r).focus = (us r).focus) :
    rebuild j side pool vs = rebuild j side pool us := by
  funext a
  unfold rebuild
  cases use j a with
  | inl => rfl
  | inr v => cases v with
    | inl => rfl
    | inr l => exact foc l

variable (hh : 0 < h) (fill : P.SK) (j : Slot q) (side : Draw P m q h)
    (pool : Index m q h → P.PK) {vs us : Fin h → Version P}

theorem patch_same (foc : ∀ r, (vs r).focus = (us r).focus)
    (p : Public.Root (User m) P)
    (eq : Repeated.slot q p.op = j → ∀ r : Fin h, r.val < width q h p.op p.tree.depth →
      vs r = us r) :
    (clip q h (render hh fill j pool side vs)).patch p.author p.op p.tree =
    (clip q h (render hh fill j pool side us)).patch p.author p.op p.tree := by
  simp only [clip, render, machine, rebuild_same side pool foc]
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

end Proofs.BeeKEM.Security.Live.Wide.Plain
