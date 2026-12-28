module

public import Proofs.BeeKEMVariants.D1.Paths.PathPublish

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Path
open Heap Birth Stage

variable {Q M n i j : ℕ} {q : Fin Q} {v : Version Q M} {c : Change}

def destinations (n : ℕ) : Change → List ℕ
  | .keep => []
  | .grow => if n = 0 then [] else [n]
  | .replace i => [i]
  | .shrink i => if 2 ≤ n then
      if i < 2*(n-1) then [n-1,i] else [n-1]
    else []

theorem destinations_ok (legal : Legal n c) :
    (destinations n c).Nodup ∧ (destinations n c).length ≤ 2 ∧
      ∀ i ∈ destinations n c, 0 < i ∧ i < 2*n := by
  cases c with
  | keep => simp [destinations]
  | grow =>
    by_cases h : n = 0
    · simp [destinations,h]
    simp [destinations,h]
    omega
  | replace i =>
    obtain ⟨lo,hi⟩ := leaf_iff.mp legal
    simp [destinations]
    omega
  | shrink i =>
    obtain ⟨lo,hi⟩ := leaf_iff.mp legal
    simp only [destinations]
    split_ifs <;> simp <;> omega

theorem descent_exact (q : Fin Q) (j : ℕ) (old : Wired v.n v.nodes)
    (legal : Legal v.n c) :
    let p := run q j v.n (v.nodes 1) c
    p.probes = (destinations v.n c).length ∧
      p.down = ((destinations v.n c).map (Nat.log 2)).sum := by
  cases c with
  | keep => exact ⟨rfl,rfl⟩
  | grow =>
    by_cases h : v.n = 0
    · simp [destinations,h,run,extend]
    have e := seek_spec old (v := v.n) (by omega) (by omega)
    simp [destinations,h,run,extend,e]
  | replace i =>
    obtain ⟨lo,hi⟩ := leaf_iff.mp legal
    simp [destinations,run,change,seek_spec old (by omega) hi]
  | shrink i =>
    obtain ⟨lo,hi⟩ := leaf_iff.mp legal
    by_cases h : 2 ≤ v.n
    · have e := seek_spec old (v := v.n-1) (by omega) (by omega)
      by_cases a : i < 2 * (v.n-1)
      · simp [destinations,h,a,run,contract,e,seek_spec old (by omega) hi]
      simp [destinations,h,a,run,contract,e]
    simp [destinations,h,run,contract,keep]

def overwritten (n : ℕ) (c : Change) (i : ℕ) : Prop :=
  match c with
  | .keep => False
  | .grow => i = 2*n ∨ i = 2*n+1
  | .replace k => i = k
  | .shrink k => i = k ∨ i = n-1

theorem reused (q : Fin Q) (fresh : i ∉ (edit q j v c).dirty)
    (same : ¬ overwritten v.n c i) :
    (edit q j v c).nodes i = v.nodes i := by
  cases c with
  | keep => rfl
  | grow =>
    obtain ⟨l,r⟩ := not_or.mp same
    dsimp only [edit,grow] at fresh ⊢
    rw [build_old _ fresh,growBase,Function.update_of_ne r,Function.update_of_ne l]
  | replace k =>
    dsimp only [edit,rotate] at fresh ⊢
    rw [build_old _ fresh,Function.update_of_ne same]
  | shrink k =>
    obtain ⟨ne,lt⟩ := not_or.mp same
    dsimp only [edit,shrink] at fresh ⊢
    rw [build_old _ fresh,shrinkBase]
    dsimp only
    rw [Function.update_of_ne lt,Function.update_of_ne ne]

theorem fringe (q : Fin Q) (j : ℕ) (old : Wired v.n v.nodes) (legal : Legal v.n c)
    {y : Node (Symbol Q M)} (hit : (i,y) ∈ (run q j v.n (v.nodes 1) c).out.writes)
    (s : Bool) (clean : side i s ∉ (edit q j v c).dirty)
    (same : ¬ overwritten v.n c (side i s)) :
    branch y (side i s) = v.nodes (side i s) :=
  ((edit_spec q j old legal).children hit s).trans (reused q clean same)

end BeeKEMVariants.Dynamic.D1Path
