module

public import Proofs.BeeKEM.Security.LiveMultiBound
public import Proofs.BeeKEM.Security.CostPathScope
public import Proofs.BeeKEM.Security.RepeatedDraw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public

open IdealSecret

variable {U T : Type} {P : Suite} {n q : Nat}

namespace Program

theorem All.mono {p : Program U P n T} {a b : Root U P → Prop}
    (h : p.All a) (le : ∀ x, a x → b x) : p.All b := by
  induction p with
  | stop => trivial
  | ask _ _ _ ih | reveal _ _ ih => exact ⟨le _ h.1, fun z ↦ ih z (h.2 z)⟩

theorem All.bounded {p : Program U P n T}
    (h : p.All (fun x ↦ 0 < x.op ∧ x.op ≤ q)) (out : Root U P → Bits n) :
    (p.fill out).Bounded q := by
  induction p with
  | stop => trivial
  | reveal _ _ ih => exact fun z ↦ ih z (h.2 z)
  | ask x _ _ ih =>
    have lim := h.1
    exact ⟨by omega, fun z ↦ ih z (h.2 z)⟩

end Program

namespace Inputs

variable [DecidableEq U] (I : Inputs U P) (k : Nat)
    {A : Game.Player U (Controller.Reply n (Reply U P))}

theorem read_lt {s : State U P} {u : U} {c : Nat} {p : Root U P}
    (pos : 0 ∉ Cost.Path.Scope.visible s.1) (hit : read s u c = some p) :
    0 < p.op ∧ p.op < boundary s.1 := by
  obtain ⟨_, _, g, present, _, mem, _⟩ := address hit
  rw [present] at pos ⊢
  have ne : p.op ≠ 0 := fun eq ↦ pos (eq ▸ mem)
  exact ⟨Nat.pos_of_ne_zero ne, lt_nextId mem⟩

theorem plain_lt {s : State U P} {r : Request U} {p : Root U P}
    (pos : 0 ∉ Cost.Path.Scope.visible s.1)
    (hit : (I.plain k s r).reply = .inr (some p)) :
    0 < p.op ∧ p.op < boundary s.1 := by
  cases r with
  | challenge u c | reveal u c => exact read_lt (u := u) (c := c) pos (Sum.inr.inj hit)
  | _ => contradiction

theorem script_all (s : State U P) (j : Nat) (save : Transcript U → T)
    {a : Strategy U (Controller.Reply n (Reply U P))} {remaining : Nat}
    (limit : a.Within remaining) (room : boundary s.1 + remaining ≤ q + 1)
    (pos : 0 ∉ Cost.Path.Scope.visible s.1) :
    (I.script k s j save a).All (fun p ↦ 0 < p.op ∧ p.op ≤ q) := by
  induction a generalizing s j save remaining with
  | stop => trivial
  | ask r _ ih =>
    cases remaining with
    | zero => contradiction
    | succ m =>
      rw [script]
      apply Program.reading_all
      · intro p hit
        obtain ⟨hp, lt⟩ := I.plain_lt k (s := s) (r := r) pos hit
        exact ⟨hp, by omega⟩
      · have growth := I.plain_growth k s r
        exact fun y ↦ ih y _ _ _ (limit y) (by omega)
          ((Cost.Path.Scope.plain_stable I k s r).1.positive pos)

theorem tree_positive (queries : Game.QueryBound A q) :
    (I.tree A k).All (fun p ↦ 0 < p.op ∧ p.op ≤ q) := by
  apply I.script_all k (none, ∅) 0 id (queries _)
  · change 1 + q ≤ q + 1
    omega
  · exact Finset.notMem_empty _

theorem tree_all (queries : Game.QueryBound A q) :
    (I.tree A k).All (fun p ↦ p.op ≤ q) :=
  (I.tree_positive k queries).mono fun _ h ↦ h.2

theorem tree_bounded (queries : Game.QueryBound A q) (out : Root U P → Bits n) :
    ((I.tree A k).fill out).Bounded q :=
  (I.tree_positive k queries).bounded out

theorem tree_once (A : Game.Player U (Controller.Reply n (Reply U P)))
    (k : Nat) (out : Root U P → Bits n) :
    ((I.tree A k).fill out).Once (fun _ ↦ True) :=
  Cost.Path.Scope.tree_once I A k out

theorem tree_slot (queries : Game.QueryBound A (q+1)) (i : Repeated.Slot q) :
    (I.tree A k).All (fun p ↦ Repeated.slot q p.op = i ↔ p.op - 1 = i.val) := by
  refine (I.tree_all k queries).mono fun p le ↦ ?_
  rw [Fin.ext_iff, Repeated.slot_val le]

end Inputs
end Proofs.BeeKEM.Security.Live.Public
