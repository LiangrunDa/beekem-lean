module

public import Mathlib.Data.List.FinRange

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many

variable {n u r d w i : Nat} {edge : Fin n → Fin n → Bool}

abbrev Vertices (n : Nat) := List (Fin n)
abbrev Paint (n d : Nat) := Vector (Fin d) n

def atVertex (c : Paint n d) (a : Fin n) : Fin d := c[a.val]

def Valid (edge : Fin n → Fin n → Bool) (s : Vertices n) (c : Fin n → Fin d) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, edge a b = true → c a ≠ c b

def Colorable (edge : Fin n → Fin n → Bool) (s : Vertices n) (d : Nat) : Prop :=
  ∃ c : Fin n → Fin d, Valid edge s c

theorem Valid.restrict {s t : Vertices n} {c : Fin n → Fin d}
    (ok : Valid edge s c) (sub : t ⊆ s) : Valid edge t c :=
  fun a ha b hb ↦ ok a (sub ha) b (sub hb)

theorem Colorable.restrict {s t : Vertices n}
    (ok : Colorable edge s d) (sub : t ⊆ s) : Colorable edge t d :=
  ok.imp fun _ h ↦ h.restrict sub

def neighbors (edge : Fin n → Fin n → Bool) (s : Vertices n) (a : Fin n) : Vertices n :=
  s.filter (edge a)

def Sparse (edge : Fin n → Fin n → Bool) (s : Vertices n) (d : Nat) : Prop :=
  ∀ a ∈ s, (neighbors edge s a).length < d

def unused (pos : 0 < d) (bad : List (Fin d)) : Fin d :=
  ((List.finRange d).find? fun i ↦ !bad.contains i).getD ⟨0,pos⟩

theorem unused_good (pos : 0 < d) (bad : List (Fin d)) (small : bad.length < d) :
    unused pos bad ∉ bad := by
  unfold unused
  cases h : (List.finRange d).find? (fun i ↦ !bad.contains i) with
  | some x =>
    have hit := List.find?_some h
    simpa using hit
  | none =>
    have sub : List.finRange d ⊆ bad := by
      intro x hx
      have miss := List.find?_eq_none.mp h x hx
      simpa using miss
    have over := (List.nodup_finRange d).length_le_of_subset sub
    rw [List.length_finRange] at over
    exact (Nat.not_lt.mpr over small).elim

def update (c : Paint n d) (a : Fin n) (i : Fin d) : Paint n d :=
  Vector.ofFn fun b ↦ if b = a then i else atVertex c b

def greedy (pos : 0 < d) (edge : Fin n → Fin n → Bool) : Vertices n → Paint n d
  | [] => Vector.ofFn fun _ ↦ ⟨0,pos⟩
  | a :: s =>
    let tail := greedy pos edge s
    let bad := (neighbors edge s a).map (atVertex tail)
    update tail a (unused pos bad)

theorem at_update (c : Paint n d) (a b : Fin n) (i : Fin d) :
    atVertex (update c a i) b = if b = a then i else atVertex c b := by
  simp only [update,atVertex,Vector.getElem_ofFn]

theorem greedy_valid (pos : 0 < d) (symm : ∀ a b, edge a b = edge b a)
    (s : Vertices n) (nd : s.Nodup) (loops : ∀ a ∈ s, edge a a ≠ true) (low : Sparse edge s d) :
    Valid edge s (atVertex (greedy pos edge s)) := by
  induction s with
  | nil => simp [Valid]
  | cons a s ih =>
    obtain ⟨out,unique⟩ := List.nodup_cons.mp nd
    have bound : ∀ x ∈ a :: s, (neighbors edge s x).length < d := by
      intro x hx
      exact lt_of_le_of_lt ((List.Sublist.cons a (List.Sublist.refl s)).filter
        (edge x)).length_le (low x hx)
    have tail := ih unique (fun x hx ↦ loops x (List.mem_cons_of_mem _ hx)) (fun x hx ↦ bound x (List.mem_cons_of_mem _ hx))
    have fresh : ∀ b ∈ s, edge a b = true →
        atVertex (greedy pos edge (a :: s)) a ≠ atVertex (greedy pos edge (a :: s)) b := by
      intro b hb ab
      have ne : b ≠ a := fun e ↦ out (e ▸ hb)
      simp only [greedy,at_update,ite_eq_right ne]
      intro eq
      refine unused_good pos _ ?_ (eq.symm ▸ List.mem_map_of_mem
        (f := atVertex (greedy pos edge s)) (List.mem_filter.mpr ⟨hb,ab⟩))
      rw [List.length_map]
      exact bound a (List.mem_cons_self ..)
    intro x hx y hy hit
    rcases List.mem_cons.mp hx with rfl | tx <;> rcases List.mem_cons.mp hy with rfl | ty
    · exact (loops _ (List.mem_cons_self ..) hit).elim
    · exact fresh _ ty hit
    · exact (fresh _ tx ((symm _ _).trans hit)).symm
    · have nx : x ≠ a := fun e ↦ out (e ▸ tx)
      have ny : y ≠ a := fun e ↦ out (e ▸ ty)
      simp only [greedy,at_update,ite_eq_right nx,ite_eq_right ny]
      exact tail x tx y ty hit

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many
