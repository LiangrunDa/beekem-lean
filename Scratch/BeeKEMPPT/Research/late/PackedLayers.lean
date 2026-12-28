import Proofs.BeeKEM.Crypto
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic

namespace Proofs.BeeKEM.PackedLayers

variable {P : Suite} {D N : ℕ}

abbrev Grid (P : Suite) (D N : ℕ) := Fin D → Fin N → P.CT

structure Table (P : Suite) (D N : ℕ) where
  focus : Fin D → P.PK
  old : Fin N → P.PK
  rep : Fin N → Fin N
  last : P.SK
  coin : Fin D → Fin N → P.Coins
  pad : Grid P D N

namespace Table

variable (t : Table P D N)

structure Available (P : Suite) {D N : ℕ} (j : Fin D) (i : Fin N) where
  focus : ∀ k : Fin D, k ≠ j → P.SK
  old : ∀ a : Fin N, a ≠ i → P.SK

def restrict (K : Keys P) (j : Fin D) (i : Fin N) : Available P j i where
  focus k _ := K.sk (t.focus k)
  old a _ := K.sk (t.old a)

def birth (K : Keys P) (k : Fin D) : P.SK :=
  if h : k.val + 1 < D then K.sk (t.focus ⟨k.val + 1, h⟩) else t.last

def localBirth {j : Fin D} {i : Fin N} (v : Available P j i) (k : Fin D)
    (hk : j ≤ k) : P.SK :=
  if h : k.val + 1 < D then v.focus ⟨k.val + 1, h⟩ (by
    rw [Ne, Fin.ext_iff]
    change ¬ k.val + 1 = j.val
    omega) else t.last

theorem localBirth_eq (K : Keys P) (j : Fin D) (i : Fin N) (k : Fin D)
    (hk : j ≤ k) : t.localBirth (t.restrict K j i) k hk = t.birth K k := by
  simp [localBirth, birth, restrict]

def real (K : Keys P) (k : Fin D) (a : Fin N) : P.CT :=
  P.enc (P.share (t.old a) (K.sk (t.focus k))) (t.birth K k) (t.coin k a)

def cut (K : Keys P) (u w : ℕ) : Grid P D N := fun k a ↦
  if k.val < u ∨ k.val = u ∧ (t.rep a).val < w then t.pad k (t.rep a)
  else t.real K k (t.rep a)

def useBox {j : Fin D} {i : Fin N} (v : Available P j i) (c : P.CT) : Grid P D N :=
  fun k a ↦
    if hk : k < j then t.pad k (t.rep a)
    else if he : k = j then
      if t.rep a < i then t.pad k (t.rep a)
      else if ha : t.rep a = i then c
      else P.enc (P.share (t.focus k) (v.old (t.rep a) ha))
        (t.localBirth v k (le_of_not_gt hk)) (t.coin k (t.rep a))
    else P.enc (P.share (t.old (t.rep a)) (v.focus k he))
      (t.localBirth v k (le_of_not_gt hk)) (t.coin k (t.rep a))

def useKey {j : Fin D} {i : Fin N} (v : Available P j i) (u : P.DK) : Grid P D N :=
  t.useBox v (P.enc u (t.localBirth v j le_rfl) (t.coin j i))

theorem reuse (j : Fin D) (i : Fin N) (v : Available P j i) (c : P.CT) (k : Fin D)
    (a b : Fin N) (h : t.rep a = t.rep b) :
    t.useBox v c k a = t.useBox v c k b := by
  simp [useBox, h]

theorem inserted (K : Keys P) (j : Fin D) (i : Fin N) (c : P.CT) (k : Fin D)
    (a : Fin N) :
    t.useBox (t.restrict K j i) c k a =
      if k = j ∧ t.rep a = i then c else t.cut K j.val i.val k a := by
  unfold useBox cut
  by_cases he : k = j
  · subst k
    rcases lt_trichotomy (t.rep a) i with h | h | h
    · simp [h, h.ne, Fin.lt_def.mp h]
    · simp [h]
    · simp [not_lt.mpr h.le, h.ne', not_lt.mpr (Fin.lt_def.mp h).le, localBirth, birth,
        real, restrict, K.symmetry (t.old (t.rep a)) (t.focus j)]
  · by_cases h : k < j
    · simp [h, he, Fin.lt_def.mp h]
    · have hn : k.val ≠ j.val := fun e ↦ he (Fin.ext e)
      simp [h, he, hn, mt Fin.lt_def.mpr h, localBirth, birth, real, restrict]

theorem before (K : Keys P) (j : Fin D) (i : Fin N) :
    t.useKey (t.restrict K j i) (P.share (t.old i) (K.sk (t.focus j))) =
      t.cut K j.val i.val := by
  funext k a
  rw [useKey, localBirth_eq, inserted]
  split
  · next h => simp [cut, h.1, h.2, real]
  · rfl

theorem after (K : Keys P) (j : Fin D) (i : Fin N) :
    t.useBox (t.restrict K j i) (t.pad j i) = t.cut K j.val (i.val + 1) := by
  funext k a
  rw [inserted]
  split
  · next h => simp [cut, h.1, h.2]
  · next h =>
      unfold cut
      have e : (k.val < j.val ∨ k.val = j.val ∧ (t.rep a).val < i.val) ↔
          (k.val < j.val ∨ k.val = j.val ∧ (t.rep a).val < i.val + 1) := by omega
      simp only [e]

theorem skipped (j : Fin D) (i : Fin N) (v : Available P j i)
    (rep : ∀ b, t.rep (t.rep b) = t.rep b) (miss : t.rep i ≠ i)
    (c c' : P.CT) : t.useBox v c = t.useBox v c' := by
  funext k a
  have h : t.rep a ≠ i := by
    intro ha
    exact miss (ha ▸ rep a)
  simp [useBox, h]

theorem next (K : Keys P) (u : ℕ) : t.cut K u N = t.cut K (u + 1) 0 := by
  funext k a
  have h : (k.val < u ∨ k.val = u ∧ (t.rep a).val < N) ↔
      (k.val < u + 1 ∨ k.val = u + 1 ∧ (t.rep a).val < 0) := by omega
  simp only [cut, h]

def step (K : Keys P) (j : Fin D) (i : Fin N) (u : P.DK) (g : Grid P D N → ℝ) : ℝ :=
  let v := t.restrict K j i
  (g (t.useKey v (P.share (t.old i) (K.sk (t.focus j)))) - g (t.useKey v u)) +
  (g (t.useBox v (P.enc u (t.localBirth v j le_rfl) (t.coin j i))) -
    g (t.useBox v (t.pad j i)))

theorem step_eq (K : Keys P) (j : Fin D) (i : Fin N) (u : P.DK) (g : Grid P D N → ℝ) :
    t.step K j i u g = g (t.cut K j.val i.val) - g (t.cut K j.val (i.val + 1)) := by
  unfold step
  dsimp only
  rw [before, after, useKey, sub_add_sub_cancel]

private theorem telescope {n : ℕ} (f : ℕ → ℝ) :
    ∑ i : Fin n, (f i.val - f (i.val + 1)) = f 0 - f n := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ f i - f (i + 1)), Finset.sum_range_sub']

theorem total (K : Keys P) (u : Fin D → Fin N → P.DK) (g : Grid P D N → ℝ) :
    (∑ j : Fin D, ∑ i : Fin N, t.step K j i (u j i) g) =
      g (fun k a ↦ t.real K k (t.rep a)) - g (fun k a ↦ t.pad k (t.rep a)) := by
  have row (j : Fin D) :
      (∑ i : Fin N, t.step K j i (u j i) g) =
        g (t.cut K j.val 0) - g (t.cut K (j.val + 1) 0) := by
    simp_rw [step_eq, ← t.next K j.val]
    exact telescope (fun w ↦ g (t.cut K j.val w))
  simp_rw [row]
  rw [telescope (fun v ↦ g (t.cut K v 0))]
  have p : t.cut K 0 0 = fun k a ↦ t.real K k (t.rep a) := by
    funext k a
    simp [cut]
  have q : t.cut K D 0 = fun k a ↦ t.pad k (t.rep a) := by
    funext k a
    simp [cut, k.isLt]
  rw [p, q]

#print axioms useBox
#print axioms localBirth_eq
#print axioms reuse
#print axioms skipped
#print axioms total

end Table
end Proofs.BeeKEM.PackedLayers
