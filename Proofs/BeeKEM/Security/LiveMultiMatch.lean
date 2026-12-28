module

public import Proofs.BeeKEM.Security.LiveMulti

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n q k : Nat}
  {roots : Public.Root U P → Prop} {A : Game.Player U (Controller.Reply n (Reply U P))}
  {pad key : Bits n} {D : Data U Ω P n} {x : Position.Input Ω (Bits n) q}

namespace Public.Inputs

variable {I J : Inputs U P}

theorem needs_of_admits (initial : I.initial = J.initial)
    (patch : ∀ p, roots p → I.patch p.author p.op p.tree = J.patch p.author p.op p.tree)
    {s : Option (Group U P)} {r : Request U} (ok : Admits roots s r) :
    I.Needs J k s r := by
  cases r with
  | compromise => contradiction
  | create u xs =>
    cases s with
    | some => cases xs <;> trivial
    | none =>
      cases xs with
      | nil => exact congrFun initial u
      | cons => trivial
  | add _ y =>
    cases s with
    | none => trivial
    | some => exact fun _ ↦ congrFun initial y
  | update v =>
    cases s with
    | none => trivial
    | some g => exact fun legal ↦ patch ⟨v, g.rank, g.tree v⟩ (ok legal)
  | _ => cases s <;> trivial

theorem along_of_roots {s : Public.State U P}
    {a : Strategy U (Controller.Reply n (Reply U P))}
    (history : Covered s.1 roots) (many : I.FollowsRoots k roots s a)
    (initial : I.initial = J.initial)
    (patch : ∀ p, roots p → I.patch p.author p.op p.tree = J.patch p.author p.op p.tree)
    {i : Nat} (t : Nat → Bits n) (dummy z : Bits n)
    {out other : Root U P → Bits n}
    (off : ∀ p, roots p → p.op - 1 ≠ i → out p = other p) (passed : Bool) :
    I.Along k i t dummy z out J other passed s a := by
  induction a generalizing passed s with
  | stop => trivial
  | ask r next ih =>
    refine ⟨needs_of_admits initial patch many.1, ?_, ?_⟩
    · exact fun p got ne _ ↦ off p (I.read_covered k history got) ne
    · exact fun b _ ↦ ih b.2 (I.plain_covered k history many.1) (many.2 b.2) _

theorem Multi.along (many : I.Multi k A roots)
    (initial : I.initial = J.initial)
    (patch : ∀ p, roots p → I.patch p.author p.op p.tree = J.patch p.author p.op p.tree)
    {i : Nat} (t : Nat → Bits n) (dummy z : Bits n)
    {out other : Root U P → Bits n}
    (off : ∀ p, roots p → p.op - 1 ≠ i → out p = other p) :
    I.Along k i t dummy z out J other false (none, ∅) (A (.inl (.ready I.initial))) :=
  along_of_roots (covered_none _) many initial patch t dummy z off false

end Public.Inputs

namespace Data

theorem multi_hit {ω : Ω} (many : (D.publicInputs ω).Multi k A roots)
    {i : Nat} {t : Nat → Bits n} {p : Public.Root U P}
    (hit : D.targetRoot ω k A i t = some p) :
    p.op - 1 = i ∧ roots p :=
  Public.Program.locate_spec _ ((D.publicInputs ω).tree_roots k many) hit

theorem multi_none (D : Data U Ω P n)
    (many : (D.publicInputs x.2.1).Multi k A roots)
    (off : ∀ p, roots p → x.1 ≠ p.op - 1) :
    Position.select (D.controller.tree A k) Public.visible pad x = none := by
  rw [Position.select]
  split
  · cases eq : (D.controller.tree A k x.2.1).probe x.1 (Position.extend x.2.2 pad) with
    | none => rfl
    | some pair =>
      have value : (D.controller.tree A k x.2.1).value x.1 (Position.extend x.2.2 pad) =
          some pair.1 := by rw [ReadTree.value, eq, Option.map_some]
      obtain ⟨p, hit, _⟩ := D.value_hit _ _ _ _ _ value
      obtain ⟨pos, valid⟩ := multi_hit many hit
      exact False.elim (off p valid pos.symm)
  · rfl

end Data

namespace Render

variable {s : Render U P n q}

theorem multi_match (many : (D.publicInputs x.2.1).Multi k A roots)
    (idx : s.index = x.1) (coins : s.coins = x.2.2)
    (initial : (D.publicInputs x.2.1).initial = s.machine.initial)
    (patch : ∀ p, roots p → (D.publicInputs x.2.1).patch p.author p.op p.tree =
      s.machine.patch p.author p.op p.tree)
    (other : ∀ p, roots p → ∀ h : p.op - 1 ≠ s.index, D.rootOutput x.2.1 p = s.other p h)
    (value : ∀ p, roots p → p.op - 1 = x.1 → D.rootOutput x.2.1 p = key) :
    s.Matches k A pad D x key where
  index_eq := idx
  coins_eq := coins
  start := congrArg (fun f ↦ A (.inl (.ready f))) initial
  steps z _ := by
    apply many.along initial patch
    intro p hp ne
    have h : p.op - 1 ≠ s.index := by rwa [idx]
    rw [output, Public.offTarget, dite_eq_right h]
    exact other p hp h
  value p _ hit := by
    obtain ⟨pos, hp⟩ := Data.multi_hit many hit
    exact value p hp pos

end Render
end Proofs.BeeKEM.Security.Live
