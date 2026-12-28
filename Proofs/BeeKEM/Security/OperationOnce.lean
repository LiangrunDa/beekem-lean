module

public import Proofs.BeeKEM.Security.ControllerTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Controller

open IdealSecret

variable {U Ω S R T : Type} [DecidableEq U] {P : Suite} {n : Nat}
    {D : Controller U Ω S R P n} {rank : S → Nat} {s : State U S} {u : U} {c : Nat}

def available (D : Controller U Ω S R P n) (s : State U S) (i : Nat) : Prop :=
  ∀ u c, D.index s.1 u c = some (i + 1) → (u, c) ∉ s.2

namespace Numbered

variable (h : D.Numbered rank)
include h

theorem consumed {z : Bits n} (read : D.read s u c = some z) :
    let a := D.fetch s u c
    let i := a.op - 1
    D.available s i ∧ ¬ D.available a.state i ∧ i+1 < rank s.1 := by
  obtain ⟨new, e, _, idx, seen, _, _⟩ := read_iff.mp read
  obtain ⟨pos, bound⟩ := h.present s.1 e seen
  have eq : (D.fetch s u c).op - 1 + 1 = e := by
    simp only [fetch, idx, Option.getD_some]
    omega
  have target := idx.trans (congrArg some eq.symm)
  refine ⟨?_, fun later ↦ later u c target (fetch_used read), eq.trans_lt bound⟩
  intro v d found
  rw [h.unique _ _ _ _ _ _ found target]
  exact new

theorem next (k : Nat) (x : Ω) (s : State U S) (r : Request U) :
    let a := D.plain k x s r
    rank a.state.1 ≤ rank s.1 + 1 ∧
    (∀ i, D.available a.state i → D.available s i) := by
  have count : rank (D.plain k x s r).state.1 ≤ rank s.1 + 1 := by
    cases r with
    | challenge | reveal => exact Nat.le_succ _
    | _ => exact h.grow k x s.1 _ (by simp) (by simp)
  have subs : s.2 ⊆ (D.plain k x s r).state.2 := by
    cases r with
    | challenge | reveal => exact fetch_mono _ _ _ _
    | _ => exact Finset.Subset.refl _
  refine ⟨count, fun i later v d found used ↦ later v d ?_ (subs used)⟩
  cases r with
  | challenge | reveal => exact found
  | _ => exact h.stable k x s.1 _ (by simp) (by simp) v d _ found

theorem reading_once (k : Nat) (x : Ω) (s : State U S) (j : Nat) (r : Request U)
    (go : Reply n R → ReadTree (Bits n) T)
    (tail : ∀ z, (go z).Once (D.available (D.plain k x s r).state)) :
    (D.reading s r j (D.plain k x s r) go).Once (D.available s) := by
  have le := (h.next k x s r).2
  have ordinary (z) := (tail z).mono le
  cases r with
  | reveal u c | challenge u c =>
    rw [reading]
    split
    · exact ordinary _
    · rename_i z got
      obtain ⟨now, spent, _⟩ := h.consumed got
      refine ⟨now, fun y ↦ (tail _).mono (fun i hi ↦ ⟨le i hi, ?_⟩)⟩
      intro eq
      subst i
      exact spent hi
  | _ => exact ordinary _

theorem script_once (k : Nat) (x : Ω) (s : State U S) (j : Nat)
    (save : Transcript U → T) (a : Strategy U (Reply n R)) :
    (D.script k x s j save a).Once (D.available s) := by
  induction a generalizing s j save with
  | stop => trivial
  | ask r next ih =>
    rw [script]
    exact h.reading_once _ _ _ _ _ _ (fun z ↦ ih z _ _ _)

theorem tree_once (A : Game.Player U (Reply n R)) (k : Nat) (x : Ω) :
    (D.tree A k x).Once (fun _ ↦ True) :=
  (h.script_once _ _ _ _ id _).mono (fun _ _ ↦ trivial)

theorem script_bounded (k : Nat) (x : Ω) (s : State U S) (j : Nat) (save : Transcript U → T)
    {a : Strategy U (Reply n R)} {q m : Nat} (limit : a.Within q)
    (remaining : rank s.1 + q ≤ m + 1) : (D.script k x s j save a).Bounded m := by
  induction a generalizing s j save q with
  | stop => trivial
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      rw [script]
      let b := D.plain k x s r
      let go := fun z ↦ D.script k x b.state (j + r.cost) (fun t ↦ save (t.record r b)) (next z)
      have bound : rank b.state.1 ≤ rank s.1 + 1 := (h.next k x s r).1
      have tail (z) : (go z).Bounded m := ih z _ _ _ (limit z) (by omega)
      change (D.reading s r j b go).Bounded m
      clear_value go
      cases r with
      | challenge u c =>
        rw [reading]
        split
        · exact tail _
        · rename_i _ got
          have lt : b.op - 1 + 1 < rank s.1 := (h.consumed got).2.2
          exact ⟨by omega, fun _ ↦ tail _⟩
      | reveal =>
        rw [reading]
        split
        · exact tail _
        · exact fun _ ↦ tail _
      | _ => exact tail _

theorem tree_bounded {A : Game.Player U (Reply n R)} {q : Nat}
    (queries : Game.QueryBound A q) (k : Nat) (x : Ω) :
    (D.tree A k x).Bounded q := by
  apply h.script_bounded _ _ _ _ _ (queries _)
  change rank (D.init k x).1 + q ≤ q+1
  have := h.initial k x
  omega

end Numbered
end Proofs.BeeKEM.Security.Controller
