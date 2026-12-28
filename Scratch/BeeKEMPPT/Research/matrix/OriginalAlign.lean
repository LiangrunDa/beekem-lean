import Scratch.BeeKEMPPT.Research.matrix.OriginalTape

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide Finset
open scoped BigOperators

variable {n m q h b l c : ℕ}

def turn (n s : ℕ) : Equiv.Perm (Fin n) :=
  if hn : 0 < n then
    letI : NeZero n := ⟨hn.ne'⟩
    Equiv.addRight (Fin.ofNat n s)
  else Equiv.refl _

theorem turn_val (j : Fin n) {s : ℕ} (ok : j.val + s < n) :
    (turn n s j).val = j.val + s := by
  have hn : 0 < n := by omega
  let : NeZero n := ⟨hn.ne'⟩
  rw [turn, dite_eq_left hn]
  change (j.val + s % n) % n = _
  rw [Nat.mod_eq_of_lt (by omega : s < n), Nat.mod_eq_of_lt ok]

def spine (h l s : ℕ) : Equiv.Perm (Bits l × Tail h l) :=
  let e := Fin.snocEquiv (n := h) (fun _ ↦ Bits l)
  (e.trans (Equiv.arrowCongr (turn (h+1) s).symm (Equiv.refl _))).trans e.symm

def align (m q h l c d : ℕ) : Equiv.Perm (Later m q h l c) :=
  let e := Equiv.prodAssoc (Bits l) (Tail h l) (Coins h (Wide.count m q h) c)
  let a := turn h (h-d)
  let coin := Equiv.arrowCongr (a.prodCongr (Equiv.refl (Index m q h))).symm
    (Equiv.refl (Bits c))
  (e.symm.trans ((spine h l (h-d)).prodCongr coin)).trans e

def atDepth (u : Later m q h l c) (j : ℕ) : Bits l :=
  if hj : j < h then u.2.1 ⟨j,hj⟩ else u.1

theorem spine_read (u : Later m q h l c) (d : ℕ) (j : Fin (h+1)) :
    atDepth (align m q h l c d u) j.val =
      Fin.snoc (α := fun _ : Fin (h+1) ↦ Bits l) u.2.1 u.1 (turn (h+1) (h-d) j) := by
  let f := Fin.snoc (α := fun _ : Fin (h+1) ↦ Bits l) u.2.1 u.1
  by_cases hj : j.val < h
  · rw [atDepth, dite_eq_left hj]
    change f (turn (h+1) (h-d) (Fin.castSucc ⟨j.val,hj⟩)) = f (turn (h+1) (h-d) j)
    rfl
  · rw [atDepth, dite_eq_right hj]
    change f (turn (h+1) (h-d) (Fin.last h)) = f (turn (h+1) (h-d) j)
    rw [show j = Fin.last h by ext; simp only [Fin.val_last]; omega]

theorem at_root (u : Later m q h l c) {d : ℕ} (ok : d ≤ h) :
    atDepth (align m q h l c d u) d = u.1 := by
  let j : Fin (h+1) := ⟨d,by omega⟩
  have rot : turn (h+1) (h-d) j = Fin.last h := by
    ext
    rw [turn_val _ (by dsimp [j]; omega), Fin.val_last]
    dsimp [j]
    omega
  exact (spine_read u d j).trans (by rw [rot, Fin.snoc_last])

theorem before_root (u : Later m q h l c) {d : ℕ} (ok : d ≤ h) {j : ℕ} (small : j < d) :
    atDepth (align m q h l c d u) j = u.2.1 ⟨j + (h-d), by omega⟩ := by
  let a : Fin (h+1) := ⟨j,by omega⟩
  have rot : turn (h+1) (h-d) a = Fin.castSucc ⟨j+(h-d), by omega⟩ := by
    ext
    rw [turn_val _ (by dsimp [a]; omega)]
    rfl
  exact (spine_read u d a).trans (by rw [rot, Fin.snoc_castSucc])

theorem coins_at (u : Later m q h l c) {d : ℕ} (ok : d ≤ h) {j : ℕ} (small : j < d)
    (x : Index m q h) :
    (align m q h l c d u).2.2 (⟨j, by omega⟩,x) = u.2.2 (⟨j + (h-d), by omega⟩,x) := by
  have rot : turn h (h-d) ⟨j,by omega⟩ = ⟨j+(h-d), by omega⟩ := by
    ext
    exact turn_val _ (by dsimp; omega)
  exact congrArg (fun t ↦ u.2.2 (t,x)) rot

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
