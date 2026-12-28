module

public import Proofs.BeeKEM.Security.PhaseLearningMany
public import Proofs.BeeKEM.Security.PhaseLearningTwo

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many.Exact

variable {n u r : Nat} {edge : Fin n → Fin n → Bool}

def width (r u : Nat) := (r+2)*u^r

theorem width_zero (u : Nat) : width 0 u = 2 := by simp [width]

theorem width_step (r u : Nat) : width (r+1) u = u * width r u + u^(r+1) := by
  unfold width
  ring

theorem width_pos (r : Nat) {u : Nat} (pos : 0 < u) : 0 < width r u :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos pos)

def induced (edge : Fin n → Fin n → Bool) (s : Vertices n) (a b : Fin n) : Bool :=
  s.contains a && s.contains b && edge a b

theorem induced_iff {s : Vertices n} {a b : Fin n} :
    induced edge s a b = true ↔ (a ∈ s ∧ b ∈ s) ∧ edge a b = true := by
  simp [induced]

theorem induced_symm (symm : ∀ a b, edge a b = edge b a) (s : Vertices n) :
    ∀ a b, induced edge s a b = induced edge s b a := by
  intro a b
  rw [Bool.eq_iff_iff,induced_iff,induced_iff,symm a b]
  exact and_congr and_comm Iff.rfl

theorem induced_proper (symm : ∀ a b, edge a b = edge b a) (s : Vertices n)
    (ok : Colorable edge s 2) : Valid edge s (Two.color n (induced edge s)) := by
  obtain ⟨c,hc⟩ := ok
  have witness : ∀ a b, induced edge s a b = true → c a ≠ c b := by
    intro a b e
    obtain ⟨⟨ha,hb⟩,hit⟩ := induced_iff.mp e
    exact hc a ha b hb hit
  exact fun a ha b hb e ↦ Two.proper (induced_symm symm s) ⟨c,witness⟩ a b
    (induced_iff.mpr ⟨⟨ha,hb⟩,e⟩)

def paint (u : Nat) (pos : 0 < u) (edge : Fin n → Fin n → Bool) :
    (r : Nat) → Vertices n → Paint n (width r u)
  | 0,s =>
    let c := Two.color n (induced edge s)
    Vector.ofFn fun x ↦ Fin.cast (width_zero u).symm (c x)
  | r+1,s =>
    let c := peel edge (Nat.pow_pos pos (n := r+1)) (paint u pos edge r) u s
    Vector.ofFn fun x ↦ Fin.cast (width_step r u).symm (atVertex c x)

theorem paint_valid (pos : 0 < u) (symm : ∀ a b, edge a b = edge b a)
    (r : Nat) (s : Vertices n) (nd : s.Nodup) (size : s.length ≤ u^(r+1))
    (ok : Colorable edge s (r+2)) :
    Valid edge s (atVertex (paint u pos edge r s)) := by
  induction r generalizing s with
  | zero =>
    intro x hx y hy hit eq
    have val := congrArg Fin.val eq
    simp only [paint,atVertex,Vector.getElem_ofFn,Fin.val_cast] at val
    exact induced_proper symm s ok x hx y hy hit (Fin.ext val)
  | succ r ih =>
    have cap : s.length ≤ u*u^(r+1) := by
      rwa [Nat.mul_comm,← Nat.pow_succ]
    have go := peel_valid (r := r+1) (d := u^(r+1)) (Nat.pow_pos pos) symm
      (paint u pos edge r) ih u s nd cap ok
    intro x hx y hy hit eq
    have val := congrArg Fin.val eq
    simp only [paint,atVertex,Vector.getElem_ofFn,Fin.val_cast] at val
    exact go x hx y hy hit (Fin.ext val)

def color (r u : Nat) (pos : 0 < u) (n : Nat) (edge : Fin n → Fin n → Bool) :
    Fin n → Fin (width r u) :=
  atVertex (paint u pos edge r (List.finRange n))

theorem proper (pos : 0 < u) (bound : n ≤ u^(r+1))
    (symm : ∀ a b, edge a b = edge b a)
    (existsC : ∃ c : Fin n → Fin (r+2), ∀ a b, edge a b = true → c a ≠ c b) :
    ∀ a b, edge a b = true → color r u pos n edge a ≠ color r u pos n edge b := by
  obtain ⟨c,hc⟩ := existsC
  have ok : Colorable edge (List.finRange n) (r+2) := ⟨c,fun x _ y _ ↦ hc x y⟩
  have valid := paint_valid pos symm r _ (List.nodup_finRange n) (by simpa using bound) ok
  exact fun x y ↦ valid x (List.mem_finRange x) y (List.mem_finRange y)

theorem saves (r u : Nat) : Many.width (r+1) u = u * width r u := by
  unfold width Many.width
  ring

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many.Exact
