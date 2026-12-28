module

public import Proofs.BeeKEM.Security.LiveGuardMoves

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public

open IdealSecret

variable {U : Type} [DecidableEq U] {P : Suite} {n : Nat}

def permits (i : Nat) (pick : Root U P → Bool) : Option (Group U P) → Request U → Bool
  | some g, .update u =>
    if ((g.tree u).key u).isSome = true ∧ g.rank = i+1 then pick ⟨u, g.rank, g.tree u⟩ else true
  | _, _ => true

variable {i k : Nat} {pick : Root U P → Bool} {give : U → P.PK → Bool}
    {r : Request U} {g : Option (Group U P)} {ls rs : List (U × List P.PK)}

omit [DecidableEq U] in
theorem given_append : Given (P := P) give (ls ++ rs) ↔ Given (P := P) give ls ∧
    Given (P := P) give rs := by
  constructor
  · exact fun all ↦ ⟨fun x ps h ↦ all x ps (List.mem_append_left _ h),
      fun x ps h ↦ all x ps (List.mem_append_right _ h)⟩
  · rintro ⟨l, r⟩ x ps h
    exact (List.mem_append.mp h).elim (l x ps) (r x ps)

omit [DecidableEq U] in
@[simp] theorem given_nil : Given (P := P) give [] := fun _ _ h ↦ nomatch h

namespace Inputs

section Definitions

variable (I : Inputs U P) (k i : Nat) (t : Nat → Bits n) (dummy z : Bits n)
    (out : Root U P → Bits n) (pick : Root U P → Bool) (give : U → P.PK → Bool)

def checkHeld (s : Option (Group U P)) (r : Request U) : Bool :=
  (I.release k s r).all fun e ↦ e.2.all (give e.1)

def guardRun (passed : Bool) (s : State U P) :
    Strategy U (Controller.Reply n (Reply U P)) → Option (Transcript U)
  | .stop b => if passed then some ⟨graph s, [], b, false⟩ else none
  | .ask r next =>
    if permits i pick s.1 r && I.checkHeld k give s.1 r then
      let a := I.plain k s r
      (move i t dummy z out passed r a).bind fun b ↦
        (guardRun b.1 a.state (next b.2)).map fun tr ↦ tr.record r a
    else none

def guarded (other : ∀ p : Root U P, p.op - 1 ≠ i → Bits n)
    (test : Root U P → Bool) (access : U → P.PK → Bool)
    (A : Game.Player U (Controller.Reply n (Reply U P))) : Option (Transcript U) :=
  I.guardRun k i t dummy z (offTarget i dummy other) test access false (none, ∅)
    (A (.inl (.ready I.initial)))

end Definitions

variable {I J : Inputs U P} {roots : Root U P → Prop} {any : U → P.PK → Prop}

theorem checkHeld_iff :
    I.checkHeld k give g r = true ↔ Given (P := P) give (I.release k g r) := by
  simp only [checkHeld, List.all_eq_true, Given]
  exact ⟨fun h x ps ↦ h (x, ps), fun h ⟨x, ps⟩ ↦ h x ps⟩

theorem checkHeld_eq (initial : I.initial = J.initial) :
    I.checkHeld k give g r = J.checkHeld k give g r := by
  cases r with
  | compromise x => simp only [checkHeld, release, retained_eq initial]
  | _ => rfl

theorem OpenAt.guarded_needs (ok : I.OpenAt k roots any g r)
    (initial : I.initial = J.initial)
    (patch : ∀ p, roots p → (p.op = i+1 → pick p = true) →
      I.patch p.author p.op p.tree = J.patch p.author p.op p.tree)
    (held : I.Agrees J (fun x p ↦ give x p = true))
    (chosen : permits i pick g r = true) (valid : I.checkHeld k give g r = true) :
    I.Needs J k g r := by
  cases r with
  | compromise x =>
    rw [Needs, ← retained_eq initial]
    exact held _ _ ((checkHeld_iff.mp valid) x _ (List.mem_singleton_self _))
  | create u xs =>
    cases g with
    | some => cases xs <;> trivial
    | none =>
      cases xs with
      | cons => trivial
      | nil => exact congrFun initial u
  | add _ y =>
    cases g with
    | none => trivial
    | some => exact fun _ ↦ congrFun initial y
  | update u =>
    cases g with
    | none => trivial
    | some g =>
      intro legal
      refine patch ⟨u, g.rank, g.tree u⟩ (ok legal) ?_
      intro eq
      rw [permits, ite_eq_left ⟨legal, eq⟩] at chosen
      exact chosen
  | _ => cases g <;> trivial

variable {s : State U P} {a : Strategy U (Controller.Reply n (Reply U P))}
    {A : Game.Player U (Controller.Reply n (Reply U P))}

theorem FollowsOpen.guardRun_eq (many : I.FollowsOpen k roots any s a)
    (hist : Covered s.1 roots) (initial : I.initial = J.initial)
    (patch : ∀ p, roots p → (p.op = i+1 → pick p = true) →
      I.patch p.author p.op p.tree = J.patch p.author p.op p.tree)
    (held : I.Agrees J (fun x p ↦ give x p = true))
    {out other : Root U P → Bits n}
    (off : ∀ p, roots p → p.op - 1 ≠ i → out p = other p)
    (t : Nat → Bits n) (dummy z : Bits n) (passed : Bool) :
    I.guardRun k i t dummy z out pick give passed s a =
      J.guardRun k i t dummy z other pick give passed s a := by
  induction a generalizing s passed with
  | stop => rfl
  | ask r _ ih =>
    rw [guardRun, guardRun, ← checkHeld_eq initial]
    split
    · rename_i yes
      obtain ⟨chosen, ok⟩ := Bool.and_eq_true_iff.mp yes
      have eq := I.plain_eq J (s := s) (many.1.guarded_needs initial patch held chosen ok)
      have step : NeedsRoot i out other r (I.plain k s r) :=
        fun p got ne _ ↦ off p (I.read_covered k hist got) ne
      dsimp only
      rw [← eq, ← move_eq i t dummy z out passed step]
      cases move i t dummy z out passed r (I.plain k s r) with
      | none => rfl
      | some b =>
        dsimp only [Option.bind_some]
        rw [ih b.2 (many.2 b.2) (many.1.covered hist)]
    · rfl

theorem OpenMulti.guarded_eq (many : I.OpenMulti k A roots any)
    (initial : I.initial = J.initial)
    (patch : ∀ p, roots p → (p.op = i+1 → pick p = true) →
      I.patch p.author p.op p.tree = J.patch p.author p.op p.tree)
    (held : I.Agrees J (fun x p ↦ give x p = true))
    {out other : ∀ p : Root U P, p.op - 1 ≠ i → Bits n}
    (off : ∀ p, roots p → ∀ h : p.op - 1 ≠ i, out p h = other p h)
    (t : Nat → Bits n) (dummy z : Bits n) :
    I.guarded k i t dummy z out pick give A = J.guarded k i t dummy z other pick give A := by
  rw [guarded, guarded, ← initial]
  apply FollowsOpen.guardRun_eq many (covered_none _) initial patch held
  intro p hp h
  rw [offTarget, offTarget, dite_eq_right h, dite_eq_right h, off p hp h]

end Inputs
end Proofs.BeeKEM.Security.Live.Public
