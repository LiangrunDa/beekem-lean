module

public import Proofs.BeeKEM.Security.LiveBroadcastDeliver

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {a b : U} {xs us : List U} {e i j r k : Nat}

def moves (r : Nat) (xs : List U) : List (Request U) := xs.flatMap fun u ↦ steps u r

def moveLog (r : Nat) : Nat → List U → List (Query U)
  | _, [] => []
  | e, x :: xs => turns x e r ++ moveLog r (e+r) xs

def expose (xs : List U) : List (Request U) := xs.map .compromise

variable [DecidableEq U] {s v : View} {g z : Public.Group U P} {I : Public.Inputs U P}

def exposeLog (g : Public.Group U P) (us : List U) : List (Query U) :=
  us.map fun u ↦ .compromise u (g.inbox u)

def rolled (I : Public.Inputs U P) (r : Nat) (g : Public.Group U P) : List U → Public.Group U P
  | [] => g
  | a :: xs => rolled I r (rotate I g a r) xs

def Rotated (I : Public.Inputs U P) (s : View) (a : U) (e r : Nat) (z : Public.Group U P) : Prop :=
  ∃ b, b.inbox a = s ∧ b.rank = e ∧ Recovery.Trail (rotate I b a r) z ∧
    z.inbox a = (rotate I b a r).inbox a

namespace Rotated

variable (h : Rotated I s a e r z)
include h

theorem window : Window z.net.dag s (z.inbox a) e r := by
  obtain ⟨g, prior, num, history, box⟩ := h
  refine ⟨?_, fun j lt ↦ ?_⟩
  · rw [box, rotate.inbox, prior, num]
  · rw [← num, history.old.past _ (rotate.issued I g a lt),
      rotate.past I g a lt, prior]

theorem held {Ω : Type} {n : Nat} (D : Data U Ω P n) (x : Ω)
    (same : I = D.publicInputs x) (pos : 0 < k) (le : k ≤ r) :
    (I.snapshot (some z) k a).held = latestPairs D x a (e+r) k := by
  subst I
  obtain ⟨g, _, num, history, box⟩ := h
  let I := D.publicInputs x
  have old := history.old.restrict ((rotate I g a r).sub a)
  have live : z.net.issued (z.inbox a) a ≠ ∅ := by
    rw [box, old.issued]
    exact rotate.issued_ne I g a (pos.trans_le le)
  simp only [Public.Inputs.snapshot, Public.Inputs.retained, ite_eq_right live]
  rw [box, old.archive, rotate.keys g a D x le, num]
  rfl

end Rotated

variable (I : Public.Inputs U P) (k : Nat) (used : Finset (U × Nat)) (r : Nat)

theorem rolled.trail (g : Public.Group U P) (xs : List U) : Recovery.Trail g (rolled I r g xs) := by
  induction xs generalizing g with
  | nil => exact Recovery.Trail.refl _
  | cons x xs ih =>
    have post : Recovery.Trail g (rotate I g x r) := ⟨rotate.seen I g x r, rotate.old I g x r⟩
    exact post.trans (ih _)

theorem rolled.untouched (g : Public.Group U P) (miss : a ∉ xs) :
    (rolled I r g xs).inbox a = g.inbox a := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    have ne : a ≠ x := fun eq ↦ miss (eq ▸ List.mem_cons_self)
    rw [rolled, ih _ (fun hit ↦ miss (List.mem_cons_of_mem _ hit)), rotate.other I g x r ne]

theorem rolled.run (active : Rejoin.Active v us g) (sub : xs ⊆ us) :
    Run I k (some g, used) (moves r xs) (some (rolled I r g xs), used) (moveLog r g.rank xs) := by
  induction xs generalizing g with
  | nil => exact Run.nil _ _ _
  | cons x xs ih =>
    have mem : x ∈ us := sub List.mem_cons_self
    have first := Rejoin.Active.rotations I k used active mem r
    have rest := ih (active.rotated I mem r) (fun {_} hx ↦ sub (List.mem_cons_of_mem _ hx))
    rw [rotate.rank] at rest
    exact first.append rest

theorem rolled.every (good : xs.Nodup) (sync : ∀ u ∈ xs, g.inbox u = s) (mem : a ∈ xs) :
    ∃ e, Rotated I s a e r (rolled I r g xs) ∧
      ∀ j < r, Query.update a (e+j) ∈ moveLog r g.rank xs := by
  induction xs generalizing g with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨skip, unique⟩ := List.nodup_cons.mp good
    rcases List.mem_cons.mp mem with rfl | inside
    · exact ⟨g.rank, ⟨g, sync a List.mem_cons_self, rfl, trail I r _ _, untouched I r _ skip⟩,
        fun _ lt ↦ List.mem_append_left _ (turns_mem a g.rank lt)⟩
    have next (u : U) (hu : u ∈ xs) : (rotate I g x r).inbox u = s := by
      have ne : u ≠ x := fun eq ↦ skip (eq ▸ hu)
      rw [rotate.other _ _ _ _ ne, sync u (List.mem_cons_of_mem _ hu)]
    obtain ⟨e, ok, sent⟩ := ih unique next inside
    rw [rotate.rank] at sent
    exact ⟨e, ok, fun _ lt ↦ List.mem_append_right _ (sent _ lt)⟩

theorem expose_run (g : Public.Group U P) (us : List U) :
    Run I k (some g, used) (expose us) (some g, used) (exposeLog g us) := by
  induction us with
  | nil => exact Run.nil _ _ _
  | cons u us ih => exact Run.cons rfl rfl ih

theorem expose_responses {n : Nat} (out : Public.Root U P → Bits n) (t : Nat → Bits n)
    (w : Nat → Bool) (j : Nat) (g : Public.Group U P) (us : List U) :
    responses I k out t w (some g, used) j (expose us) =
      us.map fun u ↦ .inl (.snapshot (I.snapshot (some g) k u)) := by
  induction us with
  | nil => rfl
  | cons u us ih => exact congrArg (List.cons _) ih

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast
