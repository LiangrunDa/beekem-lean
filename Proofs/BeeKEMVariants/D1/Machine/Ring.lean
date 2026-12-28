module

public import Proofs.BeeKEM.Wallet
public import Mathlib.Data.List.Range

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Ring

open Proofs.BeeKEM

variable {A : Type} {k n d i j : ℕ}

structure Header where
  count : ℕ
  cursor : ℕ

def Header.width (h : Header) (k : ℕ) := min h.count k

def Header.good (h : Header) (k : ℕ) : Prop :=
  h.cursor ≤ min h.count k ∧
  (h.count < k → h.cursor = h.count) ∧ (0 < k → h.cursor < k)

def Header.inc (h : Header) (k : ℕ) : Header :=
  ⟨h.count+1, if k = 0 ∨ h.cursor+1 = k then 0 else h.cursor+1⟩

def Header.slot (h : Header) (k d : ℕ) :=
  if d < h.cursor then h.cursor-1-d else h.width k - (d-h.cursor+1)

variable {h : Header}

theorem Header.good.inc_ok (ok : h.good k) : (h.inc k).good k := by
  unfold good inc at *
  dsimp only
  split <;> omega

theorem Header.width_inc (h : Header) (k : ℕ) :
    (h.inc k).width k = h.width k + if h.count < k then 1 else 0 := by
  unfold width inc
  dsimp only
  split <;> omega

theorem Header.good.slot_lt (ok : h.good k) (hd : d < h.width k) : h.slot k d < h.width k := by
  unfold good slot width at *
  split <;> omega

theorem Header.inv (hd : d < h.width k) : h.slot k (h.slot k d) = d := by
  unfold slot width at *
  split_ifs <;> omega

theorem Header.good.youngest (ok : h.good k) (pos : 0 < k) :
    (h.inc k).slot k 0 = h.cursor := by
  unfold good slot width inc at *
  dsimp only
  split_ifs <;> omega

theorem Header.good.oldest (ok : h.good k) (pos : 0 < k) (full : k ≤ h.count) :
    h.slot k (k-1) = h.cursor := by
  unfold good slot width at *
  split <;> omega

theorem Header.good.shift (ok : h.good k) (keep : d+1 < (h.inc k).width k) :
    d < h.width k ∧ (h.inc k).slot k (d+1) = h.slot k d ∧ h.slot k d ≠ h.cursor := by
  unfold good slot width inc at *
  dsimp only at *
  split_ifs <;> omega

theorem Header.good.inside (ok : h.good k) (pos : 0 < k) :
    h.cursor < (h.inc k).width k ∧
      ((h.count < k ∧ h.cursor = h.width k) ∨
       (k ≤ h.count ∧ h.cursor < h.width k)) := by
  unfold good width inc at *
  dsimp only
  omega

structure State (A : Type) where
  head : Header
  cells : ℕ → Option (ℕ × A)

def empty : State A := ⟨⟨0,0⟩,fun _ ↦ none⟩

def wipe (k : ℕ) (s : State A) :=
  if 0 < k ∧ k ≤ s.head.count then Function.update s.cells s.head.cursor none else s.cells

def push (k : ℕ) (s : State A) (v : A) : State A :=
  ⟨s.head.inc k, if k = 0 then s.cells else
    Function.update (wipe k s) s.head.cursor (some (s.head.count,v))⟩

variable {s : State A} {xs : List A}

structure Valid (k : ℕ) (s : State A) (xs : List A) : Prop where
  length : s.head.count = xs.length
  shape : s.head.good k
  outside : ∀ i, s.head.width k ≤ i → s.cells i = none
  inside : ∀ d, ∀ h : d < xs.length, d < k →
    s.cells (s.head.slot k d) = some (xs.length-1-d,xs[d])

theorem valid_empty (k : ℕ) : Valid k (empty : State A) [] :=
  ⟨rfl,⟨Nat.zero_le _,fun _ ↦ rfl,fun pos ↦ pos⟩,fun _ _ ↦ rfl,
    fun _ h ↦ False.elim (Nat.not_lt_zero _ h)⟩

theorem preserved (k : ℕ) (s : State A) (v : A) (ne : i ≠ s.head.cursor) :
    (push k s v).cells i = s.cells i := by
  simp only [push,wipe]
  split_ifs <;> simp [ne]

theorem push_here (pos : 0 < k) (s : State A) (v : A) :
    (push k s v).cells s.head.cursor = some (s.head.count,v) := by
  simp [push,pos.ne']

theorem Valid.push_ok (ok : Valid k s xs) (v : A) : Valid k (push k s v) (v::xs) := by
  refine ⟨congrArg Nat.succ ok.length,ok.shape.inc_ok,?_,?_⟩
  · intro i hi
    change (s.head.inc k).width k ≤ i at hi
    by_cases zero : k = 0
    · subst k
      exact ok.outside i (by simp [Header.width])
    have lt := (ok.shape.inside (Nat.pos_of_ne_zero zero)).1
    rw [preserved _ _ _ (show i ≠ s.head.cursor by omega)]
    rw [Header.width_inc] at hi
    exact ok.outside i (by omega)
  · intro d hd hdk
    change (push k s v).cells ((s.head.inc k).slot k d) = _
    cases d with
    | zero =>
      rw [ok.shape.youngest hdk,push_here hdk,ok.length]
      simp
    | succ d =>
      have future : d+1 < (s.head.inc k).width k := by
        simp only [Header.width,Header.inc,ok.length]
        rw [List.length_cons] at hd
        omega
      obtain ⟨_,eq,ne⟩ := ok.shape.shift future
      rw [List.length_cons] at hd
      rw [eq,preserved _ _ _ ne,ok.inside d (by omega) (by omega)]
      simp only [List.length_cons,List.getElem_cons_succ]
      rw [show xs.length+1-1-(d+1) = xs.length-1-d by omega]

theorem Valid.slot_spec (ok : Valid k s xs) (hi : i < s.head.width k) :
    let d := s.head.slot k i
    d < k ∧ d < xs.length ∧
    s.cells i = (xs[d]?).map (fun v ↦ (xs.length-1-d,v)) := by
  have bound := ok.shape.slot_lt hi
  rw [Header.width,ok.length] at bound
  have hl := (lt_min_iff.mp bound).1
  have hk := (lt_min_iff.mp bound).2
  have actual := ok.inside _ hl hk
  rw [Header.inv hi] at actual
  refine ⟨hk,hl,?_⟩
  rw [actual,List.getElem?_eq_getElem hl]
  rfl

theorem Valid.expired_gone (ok : Valid k s xs) {v : A} (hit : s.cells i = some (j,v)) :
    j < s.head.count ∧ s.head.count - 1 - j < k ∧
      i = s.head.slot k (s.head.count - 1 - j) := by
  by_cases hi : i < s.head.width k
  · obtain ⟨hk,hl,eq⟩ := ok.slot_spec hi
    rw [List.getElem?_eq_getElem hl,hit] at eq
    have stamp : j = xs.length - 1 - s.head.slot k i :=
      congrArg Prod.fst (Option.some.inj eq)
    rw [ok.length,show xs.length-1-j = s.head.slot k i by omega,Header.inv hi]
    exact ⟨by omega,hk,rfl⟩
  rw [ok.outside i (le_of_not_gt hi)] at hit
  contradiction

theorem Valid.clear_oldest (ok : Valid k s xs) (pos : 0 < k) (full : k ≤ s.head.count) :
    ∃ v, s.cells s.head.cursor = some (s.head.count-k,v) ∧ wipe k s s.head.cursor = none := by
  have h : k-1 < xs.length := by rw [← ok.length]; omega
  have present := ok.inside (k-1) h (by omega)
  rw [ok.shape.oldest pos full,← ok.length,show s.head.count-1-(k-1) = s.head.count-k by omega]
    at present
  exact ⟨_,present,by simp [wipe,pos,full]⟩

end BeeKEMVariants.Dynamic.D1Ring
