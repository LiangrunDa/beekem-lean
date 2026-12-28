module

public import Proofs.BeeKEM.Security.LiveOpen
public import Proofs.BeeKEM.Security.LiveAuthor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n q k i : Nat}
    {roots : Public.Root U P → Prop} {give : U → P.PK → Prop}
    {A : Game.Player U (Controller.Reply n (Reply U P))}
    {D : Data U Ω P n} {x : Position.Input Ω (Bits n) q}

namespace Public.Inputs

variable {I J : Inputs U P}

theorem OpenMulti.locate_eq (many : I.OpenMulti k A roots give)
    (initial : I.initial = J.initial)
    (patch : ∀ p, roots p → I.patch p.author p.op p.tree = J.patch p.author p.op p.tree)
    (held : I.Agrees J give)
    {f g : ∀ p : Root U P, p.op - 1 ≠ i → Bits n}
    (off : ∀ p, roots p → ∀ h : p.op - 1 ≠ i, f p h = g p h) (t : Nat → Bits n) :
    (I.tree A k).locate i f t = (J.tree A k).locate i g t := by
  rw [← many.tree_eq initial patch held]
  exact many.tree_roots.locate_eq off t

theorem FollowsOpen.along {s : State U P} {a : Strategy U (Controller.Reply n (Reply U P))}
    (many : I.FollowsOpen k roots give s a) (history : Covered s.1 roots)
    (initial : I.initial = J.initial)
    (patch : ∀ p, roots p → I.patch p.author p.op p.tree = J.patch p.author p.op p.tree)
    (held : I.Agrees J give) (t : Nat → Bits n) (dummy z : Bits n)
    {out other : Root U P → Bits n}
    (off : ∀ p, roots p → p.op - 1 ≠ i → out p = other p) (passed : Bool) :
    I.Along k i t dummy z out J other passed s a := by
  induction a generalizing passed s with
  | stop => trivial
  | ask r _ ih =>
    refine ⟨many.1.needs initial patch held, ?_, ?_⟩
    · exact fun p got ne _ ↦ off p (I.read_covered k history got) ne
    · exact fun b _ ↦ ih b.2 (many.2 b.2) (many.1.covered history) _

theorem OpenMulti.along (many : I.OpenMulti k A roots give)
    (initial : I.initial = J.initial)
    (patch : ∀ p, roots p → I.patch p.author p.op p.tree = J.patch p.author p.op p.tree)
    (held : I.Agrees J give) (t : Nat → Bits n) (dummy z : Bits n)
    {out other : Root U P → Bits n}
    (off : ∀ p, roots p → p.op - 1 ≠ i → out p = other p) :
    I.Along k i t dummy z out J other false (none, ∅) (A (.inl (.ready I.initial))) :=
  FollowsOpen.along many (covered_none _) initial patch held t dummy z off false

end Public.Inputs

namespace Data

theorem open_hit {ω : Ω} (many : (D.publicInputs ω).OpenMulti k A roots give)
    {t : Nat → Bits n} {p : Public.Root U P} (hit : D.targetRoot ω k A i t = some p) :
    p.op - 1 = i ∧ roots p :=
  Public.Program.locate_spec _ many.tree_roots hit

theorem open_target_congr (D : Data U Ω P n) (ω : Ω)
    (many : (D.publicInputs ω).OpenMulti k A roots give)
    {J : Public.Inputs U P} (initial : (D.publicInputs ω).initial = J.initial)
    (patch : ∀ p, roots p →
      (D.publicInputs ω).patch p.author p.op p.tree = J.patch p.author p.op p.tree)
    (held : (D.publicInputs ω).Agrees J give)
    {other : ∀ p : Public.Root U P, p.op - 1 ≠ i → Bits n}
    (off : ∀ p, roots p → ∀ h : p.op - 1 ≠ i, D.rootOutput ω p = other p h)
    (t : Nat → Bits n) :
    D.targetRoot ω k A i t = (J.tree A k).locate i other t :=
  many.locate_eq initial patch held off t

end Data

namespace Render

def forAuthor (s : Render U P n q) (u : U) (k : Nat)
    (A : Game.Player U (Controller.Reply n (Reply U P))) (pad : Bits n) :
    Option (Bits n → Transcript U) :=
  let p := (s.machine.tree A k).locate s.index s.other (Position.extend s.coins pad)
  if p.map Public.Root.author = some u then s.resume k A pad else none

variable {s : Render U P n q} {pad key : Bits n} {u : U}

theorem open_match (many : (D.publicInputs x.2.1).OpenMulti k A roots give)
    (idx : s.index = x.1) (coins : s.coins = x.2.2)
    (initial : (D.publicInputs x.2.1).initial = s.machine.initial)
    (patch : ∀ p, roots p → (D.publicInputs x.2.1).patch p.author p.op p.tree =
      s.machine.patch p.author p.op p.tree)
    (held : (D.publicInputs x.2.1).Agrees s.machine give)
    (other : ∀ p, roots p → ∀ h : p.op - 1 ≠ s.index, D.rootOutput x.2.1 p = s.other p h)
    (value : ∀ p, roots p → p.author = u → p.op - 1 = x.1 → D.rootOutput x.2.1 p = key)
    (hit : D.targetAuthor A k x.1 x.2.1 (Position.extend x.2.2 pad) = some u) :
    s.Matches k A pad D x key where
  index_eq := idx
  coins_eq := coins
  start := congrArg (fun f ↦ A (.inl (.ready f))) initial
  steps z _ := by
    apply many.along initial patch held
    intro p hp ne
    have h : p.op - 1 ≠ s.index := by rwa [idx]
    rw [output, Public.offTarget, dite_eq_right h]
    exact other p hp h
  value p _ eq := by
    obtain ⟨pos, hp⟩ := Data.open_hit many eq
    rw [Data.targetAuthor, eq, Option.map_some, Option.some.injEq] at hit
    exact value p hp hit pos

theorem open_select (many : (D.publicInputs x.2.1).OpenMulti k A roots give)
    (idx : s.index = x.1) (coins : s.coins = x.2.2)
    (initial : (D.publicInputs x.2.1).initial = s.machine.initial)
    (patch : ∀ p, roots p → (D.publicInputs x.2.1).patch p.author p.op p.tree =
      s.machine.patch p.author p.op p.tree)
    (held : (D.publicInputs x.2.1).Agrees s.machine give)
    (other : ∀ p, roots p → ∀ h : p.op - 1 ≠ s.index, D.rootOutput x.2.1 p = s.other p h)
    (value : ∀ p, roots p → p.author = u → p.op - 1 = x.1 → D.rootOutput x.2.1 p = key) :
    D.authorSelect A k u pad x = (s.forAuthor u k A pad).map (fun next ↦ (key, next)) := by
  have same := D.open_target_congr x.2.1 many initial patch held other (Position.extend s.coins pad)
  have au : ((s.machine.tree A k).locate s.index s.other (Position.extend s.coins pad)).map
      Public.Root.author = D.targetAuthor A k x.1 x.2.1 (Position.extend x.2.2 pad) := by
    rw [← same, idx, coins]
    rfl
  simp only [Data.authorSelect, forAuthor, au]
  split
  · rename_i hit
    exact (open_match many idx coins initial patch held other value hit).select
  · rfl

end Render
end Proofs.BeeKEM.Security.Live
