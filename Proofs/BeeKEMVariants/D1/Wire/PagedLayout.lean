module

public import Proofs.BeeKEMVariants.D1.Wire.PagedRAM

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

variable {α : Type} {r : RAM α} {s : Book α} {i j : ℕ} {p : Page α}

def Segment (r : RAM α) (i : ℕ) (p : Page α) :=
  let t := r.header i
  t.2 = p.count ∧ p.rows.size = width p.count ∧ t.1+p.rows.size ≤ r.used ∧
    ∀ j < p.rows.size, r.data (t.1+j) = cell p.rows j

structure Layout (s : Book α) (r : RAM α) : Prop where
  heads : r.heads = s.size
  used : r.used = bins s
  valid : ∀ i < r.heads, ∃ p, s[i]? = some p ∧ Segment r i p
  apart : ∀ i j, i < j → j < r.heads →
    (r.header i).1+width (r.header i).2 ≤ (r.header j).1

theorem Segment.limit (h : Segment r i p) :
    (r.header i).1+width (r.header i).2 ≤ r.used := by
  rw [h.1,← h.2.1]
  exact h.2.2.1

theorem Segment.retained (ok : Segment r i p) (hi : i < r.heads)
    (M : ℕ) (xs : List (ℕ × α)) :
    Segment (RAM.attach M r xs).val i p := by
  dsimp only [Segment,RAM.attach]
  rw [Function.update_of_ne hi.ne]
  refine ⟨ok.1,ok.2.1,ok.2.2.1.trans (Nat.le_add_right ..),?_⟩
  intro j hj
  have sl := ok.2.2.1
  rw [RAM.outside _ _ _ _ (.inl (by omega))]
  exact ok.2.2.2 j hj

theorem new_segment (r : RAM α) (M : ℕ) (xs : List (ℕ × α)) :
    Segment (RAM.attach M r xs).val r.heads (make M xs).val := by
  dsimp only [Segment,RAM.attach]
  rw [Function.update_self]
  refine ⟨rfl,?_,le_rfl,fun _ hj ↦ RAM.inside _ _ _ _ hj⟩
  rw [(make_cost ..).1,(make_cost ..).2.1]
  rfl

theorem initial_ram (h : ℕ → ℕ × ℕ) (d : ℕ → Bin α) :
    Layout #[] (RAM.start h d) :=
  ⟨rfl,rfl,fun i hi ↦ False.elim ((Nat.not_lt_zero i) hi),
    fun _ j _ hj ↦ False.elim ((Nat.not_lt_zero j) hj)⟩

theorem Layout.extend (ok : Layout s r) (M : ℕ) (xs : List (ℕ × α)) :
    Layout (append M s xs).val (RAM.attach M r xs).val := by
  constructor
  · rw [(RAM.attach_cost ..).1,(append_size ..).1,ok.heads]
  · rw [(RAM.attach_cost ..).2.1,ok.used]
    simp [bins,append,(make_cost ..).2.1]
  · intro i hi
    rw [(RAM.attach_cost ..).1] at hi
    by_cases old : i < r.heads
    · obtain ⟨p,good,seg⟩ := ok.valid i old
      refine ⟨p,?_,seg.retained old M xs⟩
      have ne : i ≠ s.size := by rw [← ok.heads]; omega
      rw [append]; dsimp only; rw [Array.getElem?_push,ite_eq_right ne]
      exact good
    have eq : i = r.heads := by omega
    rw [eq]
    exact ⟨_,by simp [append,ok.heads],new_segment r M xs⟩
  intro i j lt hj
  rw [(RAM.attach_cost ..).1] at hj
  dsimp only [RAM.attach]
  rw [Function.update_of_ne (show i ≠ r.heads by omega)]
  by_cases equal : j = r.heads
  · subst j
    rw [Function.update_self]
    obtain ⟨_,_,seg⟩ := ok.valid i lt
    exact seg.limit
  rw [Function.update_of_ne equal]
  exact ok.apart i j lt (by omega)

theorem Layout.read (ok : Layout s r) (M i o : ℕ) :
    (RAM.read M r i o).val = get M s i o := by
  by_cases hi : i < r.heads
  · obtain ⟨p,good,seg⟩ := ok.valid i hi
    rw [RAM.read,ite_eq_left hi,get,good,Option.bind_some]
    dsimp only [Page.read]
    rw [seg.1]
    split
    · rename_i lt
      rw [← seg.2.1] at lt
      dsimp only
      rw [seg.2.2.2 _ lt]
    rename_i gt
    rw [← seg.2.1] at gt
    rw [cell,Array.getElem?_eq_none (by omega)]
    rfl
  rw [RAM.read,ite_eq_right hi,get,Array.getElem?_eq_none (by rw [← ok.heads]; omega)]
  rfl

end BeeKEMVariants.Dynamic.D1Wire.Paged
