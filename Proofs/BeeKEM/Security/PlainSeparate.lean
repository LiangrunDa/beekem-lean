module

public import Proofs.BeeKEM.Security.PlainClip

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Plain

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Public.Layer

variable (e : P.SK ↪ Bits n)

def raw (x : Draw P m q h) (i : Slot q) (l : Fin h) : Bits n :=
  e (x.1 (focus i l)).2

def matrix (x : Draw P m q h) (a : Grid n q h) (start : Nat) : Grid n q h :=
  fun s ↦ if s.val < start then a s else raw e x s

def blend (x : Draw P m q h) (a : Grid n q h) (i : Slot q) (d : Fin h → Bits n) :
    Grid n q h :=
  Function.update (matrix e x a i.val) i d

def selected (x : Sample P n m q h) (d : Fin h → Bits n) (cut : Nat) (l : Fin h) : Bits n :=
  if l.val < cut then d l else e (x.1.2 l).1.2

theorem blend_eq (K : Keys P) (i : Slot q) (x : Sample P n m q h)
    (a : Grid n q h) (d : Fin h → Bits n) (s c : Nat)
    (range : i.val ≤ s ∧ s ≤ i.val+1) (now : c = if i.val < s then h else 0) :
    blend e x.1.1.2.1.1 a i (selected e x d c) =
      matrix e (world K i x) (Function.update a i d) s := by
  funext u
  by_cases eq : u = i
  · subst u
    rw [blend, Function.update_self, matrix, Function.update_self]
    funext l
    by_cases lt : i.val < s
    · simp only [selected, now, lt, l.isLt, ↓reduceIte]
    · simp only [selected, now, lt, ↓reduceIte, Nat.not_lt_zero, raw, name_now]
  · have ne := (mt Fin.ext eq)
    rw [blend, Function.update_of_ne eq, matrix, matrix, Function.update_of_ne eq]
    by_cases lt : u.val < i.val
    · rw [ite_eq_left lt, ite_eq_left (lt.trans_le range.1)]
    · have later : i < u := Fin.lt_def.mpr (by omega)
      rw [ite_eq_right lt, ite_eq_right (show ¬ u.val < s by omega)]
      funext l
      rw [raw, raw, name_later K i x later]

variable (hh : 0 < h) (fill : P.SK) (j : Slot q) (side : Draw P m q h)
    (pool : Index m q h → P.PK) (a : Grid n q h)
    {vs us : Fin h → Version P} {d₁ d₂ : Fin h → Bits n}

theorem separated (pad : Bits n) {i : Slot q} (bk : Later.Book P i) (l : Fin h)
    (foc : ∀ r, (vs r).focus = (us r).focus)
    (before : ∀ r : Fin h, r < l → vs r = us r) (except : ∀ r, r ≠ l → d₁ r = d₂ r) :
    Separated
      (Later.expose fill bk (clip q h (render hh fill j pool side vs)))
      (Later.expose fill bk (clip q h (render hh fill j pool side us)))
      (read hh pad (blend e side a j d₁)) (read hh pad (blend e side a j d₂)) (j.val+1) := by
  constructor
  · simp only [Later.expose, clip, render, machine, rebuild_same side pool foc]
  · rfl
  · intro p away
    unfold read blend
    split
    · rename_i ok
      have ne : Repeated.slot q p.op ≠ j := fun h ↦ away (slot_eq ok h)
      rw [Function.update_of_ne ne, Function.update_of_ne ne]
    · rfl
  · intro p away
    apply patch_same hh fill j side pool foc p
    intro same r lt
    unfold width at lt
    split at lt
    · rename_i ok
      exact (away (slot_eq ⟨ok.1,ok.2.1⟩ same)).elim
    · exact (Nat.not_lt_zero _ lt).elim
  · intro p _
    by_cases short : width q h p.op p.tree.depth ≤ l.val
    · exact .inr (patch_same hh fill j side pool foc p (fun _ r lt ↦ before r (lt.trans_le short)))
    left
    unfold width at short
    split at short
    · rename_i ok
      have ne : FlexEnd.level hh p ≠ l := by
        intro same
        rw [← same, FlexEnd.level_eq hh p ok.2.2] at short
        exact short le_rfl
      unfold read blend
      rw [ite_eq_left ⟨ok.1,ok.2.1⟩, ite_eq_left ⟨ok.1,ok.2.1⟩]
      by_cases same : Repeated.slot q p.op = j
      · rw [same, Function.update_self, Function.update_self, except _ ne]
      · rw [Function.update_of_ne same, Function.update_of_ne same]
    · exact (short (Nat.zero_le _)).elim

end Proofs.BeeKEM.Security.Live.Wide.Plain
