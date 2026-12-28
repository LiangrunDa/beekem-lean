module

public import Proofs.BeeKEM.Security.PhaseLearningManySize
public import Proofs.BeeKEM.Security.PhaseLearningManySplit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many

variable {n u r d w i : Nat} {edge : Fin n → Fin n → Bool}

def peel (edge : Fin n → Fin n → Bool) (pos : 0 < d) (paint : Vertices n → Paint n w) :
    (i : Nat) → Vertices n → Paint n (i*w+d)
  | 0,s => liftLow 0 w (greedy pos edge s)
  | i+1,s =>
    match center edge s d with
    | none => liftLow (i+1) w (greedy pos edge s)
    | some a =>
      let g := block edge s d a
      join i d g (paint g) (peel edge pos paint i (others s g))

theorem peel_valid (pos : 0 < d) (symm : ∀ a b, edge a b = edge b a)
    (paint : Vertices n → Paint n w)
    (works : ∀ s : Vertices n, s.Nodup → s.length ≤ d → Colorable edge s (r+1) →
      Valid edge s (atVertex (paint s)))
    (i : Nat) (s : Vertices n) (nd : s.Nodup) (size : s.length ≤ i*d)
    (ok : Colorable edge s (r+2)) :
    Valid edge s (atVertex (peel edge pos paint i s)) := by
  induction i generalizing s with
  | zero =>
    have empty : s = [] := List.eq_nil_of_length_eq_zero (by simpa using size)
    simp [empty,Valid]
  | succ i ih =>
    rw [peel]
    cases h : center edge s d with
    | none =>
      obtain ⟨c,hc⟩ := ok
      exact liftLow_valid _ _ (greedy_valid pos symm s nd (fun x hx loop ↦
        hc x hx x hx loop rfl) (center_none h))
    | some a =>
      apply join_valid
      · exact works _ (nd.sublist (block_sub ..)) (block_size h).le (block_colors ok h)
      · exact ih (others s (block edge s d a)) (nd.sublist List.filter_sublist)
          (remove_bound nd size h) (ok.restrict List.filter_sublist.subset)

def paint (u : Nat) (pos : 0 < u) (edge : Fin n → Fin n → Bool) :
    (r : Nat) → Vertices n → Paint n (width r u)
  | 0,_ => Vector.ofFn fun _ ↦ ⟨0,width_pos 0 pos⟩
  | r+1,s =>
    let c := peel edge (Nat.pow_pos pos (n := r+1)) (paint u pos edge r) u s
    Vector.ofFn fun x ↦ Fin.cast (width_step r u).symm (atVertex c x)

theorem paint_valid (pos : 0 < u) (symm : ∀ a b, edge a b = edge b a)
    (r : Nat) (s : Vertices n) (nd : s.Nodup) (size : s.length ≤ u^(r+1))
    (ok : Colorable edge s (r+1)) :
    Valid edge s (atVertex (paint u pos edge r s)) := by
  induction r generalizing s with
  | zero =>
    obtain ⟨c,hc⟩ := ok
    intro x hx y hy hit
    exact (hc x hx y hy hit (Fin.ext (by omega))).elim
  | succ r ih =>
    have cap : s.length ≤ u*u^(r+1) := by
      rwa [Nat.mul_comm,← Nat.pow_succ]
    have go := peel_valid (d := u^(r+1)) (Nat.pow_pos pos) symm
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
    (existsC : ∃ c : Fin n → Fin (r+1), ∀ a b, edge a b = true → c a ≠ c b) :
    ∀ a b, edge a b = true → color r u pos n edge a ≠ color r u pos n edge b := by
  obtain ⟨c,hc⟩ := existsC
  have ok : Colorable edge (List.finRange n) (r+1) := ⟨c,fun x _ y _ ↦ hc x y⟩
  have valid := paint_valid pos symm r _ (List.nodup_finRange n) (by simpa using bound) ok
  exact fun x y ↦ valid x (List.mem_finRange x) y (List.mem_finRange y)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many
