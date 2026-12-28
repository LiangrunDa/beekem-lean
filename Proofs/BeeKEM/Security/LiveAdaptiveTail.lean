module

public import Proofs.BeeKEM.Security.LiveAdaptiveOpen

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {a : U} {xs us : List U} {e : Nat}

def moves (r : U → Nat) (xs : List U) : List (Request U) :=
  xs.flatMap fun u ↦ steps u (r u)

def moveLog (r : U → Nat) : Nat → List U → List (Query U)
  | _, [] => []
  | e, x :: xs => turns x e (r x) ++ moveLog r (e+r x) xs

theorem moves_only {r : U → Nat} {q : Query U} (mem : q ∈ moveLog r e us) :
    ∃ u i, e ≤ i ∧ q = .update u i := by
  induction us generalizing e with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨j, le, eq⟩ := turns_only _ _ _ left
      exact ⟨x, j, le, eq⟩
    obtain ⟨u, i, le, eq⟩ := ih right
    exact ⟨u, i, by omega, eq⟩

variable [DecidableEq U] {v b : View} {g : Public.Group U P}
    (I : Public.Inputs U P) (k : Nat) (used : Finset (U × Nat)) (r : U → Nat)

def rolled (g : Public.Group U P) : List U → Public.Group U P
  | [] => g
  | x :: xs => rolled (rotate I g x (r x)) xs

theorem rolled.trail (g : Public.Group U P) (xs : List U) : Recovery.Trail g (rolled I r g xs) := by
  induction xs generalizing g with
  | nil => exact Recovery.Trail.refl _
  | cons x xs ih =>
    have old : Recovery.Trail g (rotate I g x (r x)) :=
      ⟨rotate.seen I g x (r x), rotate.old I g x (r x)⟩
    exact old.trans (ih _)

theorem rolled.untouched (g : Public.Group U P) (miss : a ∉ xs) :
    (rolled I r g xs).inbox a = g.inbox a := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    have ne : a ≠ x := fun eq ↦ miss (eq ▸ List.mem_cons_self)
    rw [rolled, ih _ (fun hit ↦ miss (List.mem_cons_of_mem _ hit)), rotate.other I g x _ ne]

theorem rolled.run (active : Rejoin.Active v us g) (sub : xs ⊆ us) :
    Run I k (some g, used) (moves r xs) (some (rolled I r g xs), used) (moveLog r g.rank xs) := by
  induction xs generalizing g with
  | nil => exact Run.nil _ _ _
  | cons x xs ih =>
    have mem : x ∈ us := sub List.mem_cons_self
    have first := Rejoin.Active.rotations I k used active mem (r x)
    have rest := ih (active.rotated I mem (r x)) (fun {_} hx ↦ sub (List.mem_cons_of_mem _ hx))
    rw [rotate.rank] at rest
    exact first.append rest

theorem rolled.every (good : xs.Nodup) (sync : ∀ u ∈ xs, g.inbox u = b) (mem : a ∈ xs) :
    ∃ e, Rotated I b a e (r a) (rolled I r g xs) ∧
      ∀ j < r a, Query.update a (e+j) ∈ moveLog r g.rank xs := by
  induction xs generalizing g with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨skip, unique⟩ := List.nodup_cons.mp good
    rcases List.mem_cons.mp mem with rfl | inside
    · exact ⟨g.rank, ⟨g, sync a List.mem_cons_self, rfl, trail I r _ _, untouched I r _ skip⟩,
        fun _ lt ↦ List.mem_append_left _ (turns_mem a g.rank lt)⟩
    have next (u : U) (hu : u ∈ xs) : (rotate I g x (r x)).inbox u = b := by
      have ne : u ≠ x := fun eq ↦ skip (eq ▸ hu)
      rw [rotate.other _ _ _ _ ne, sync u (List.mem_cons_of_mem _ hu)]
    obtain ⟨e, ok, sent⟩ := ih unique next inside
    rw [rotate.rank] at sent
    exact ⟨e, ok, fun _ lt ↦ List.mem_append_right _ (sent _ lt)⟩

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual
