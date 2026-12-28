module

public import Proofs.BeeKEM.Security.LiveMultiBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public.Inputs

variable {U : Type} [DecidableEq U] {P : Suite} {n q k : Nat}
    {roots other : Root U P → Prop} {give more : U → P.PK → Prop}

section Definitions

variable (I : Inputs U P) (k : Nat)

def OpenAt (roots : Root U P → Prop) (give : U → P.PK → Prop)
    (s : Option (Group U P)) : Request U → Prop
  | .compromise x => ∀ p ∈ I.retained s k x, give x p
  | r => Admits roots s r

def FollowsOpen (roots : Root U P → Prop) (give : U → P.PK → Prop) (s : State U P) :
    Strategy U (Controller.Reply n (Reply U P)) → Prop
  | .stop _ => True
  | .ask r next => I.OpenAt k roots give s.1 r ∧
      ∀ y, FollowsOpen roots give (I.plain k s r).state (next y)

def OpenMulti (A : Game.Player U (Controller.Reply n (Reply U P)))
    (roots : Root U P → Prop) (give : U → P.PK → Prop) : Prop :=
  I.FollowsOpen k roots give (none, ∅) (A (.inl (.ready I.initial)))

end Definitions

variable {I J : Inputs U P} {s : State U P} {r : Request U}
    {a : Strategy U (Controller.Reply n (Reply U P))}
    {A : Game.Player U (Controller.Reply n (Reply U P))}

theorem OpenAt.mono {g : Option (Group U P)} (h : I.OpenAt k roots give g r)
    (le : ∀ p, roots p → other p) (sub : ∀ x p, give x p → more x p) :
    I.OpenAt k other more g r := by
  cases r with
  | compromise x => exact fun p mem ↦ sub x p (h p mem)
  | _ => simp only [OpenAt] at h ⊢; exact Admits.mono h le

theorem FollowsOpen.mono (many : I.FollowsOpen k roots give s a)
    (le : ∀ p, roots p → other p) (sub : ∀ x p, give x p → more x p) :
    I.FollowsOpen k other more s a := by
  induction a generalizing s with
  | stop => trivial
  | ask _ _ ih => exact ⟨many.1.mono le sub, fun y ↦ ih y (many.2 y)⟩

theorem OpenMulti.mono (many : I.OpenMulti k A roots give)
    (le : ∀ p, roots p → other p) (sub : ∀ x p, give x p → more x p) :
    I.OpenMulti k A other more := FollowsOpen.mono many le sub

theorem OpenMulti.roots_mono (many : I.OpenMulti k A roots give)
    (le : ∀ p, roots p → other p) : I.OpenMulti k A other give :=
  many.mono le (fun _ _ h ↦ h)

theorem FollowsRoots.open_of (many : I.FollowsRoots k roots s a) (give : U → P.PK → Prop) :
    I.FollowsOpen k roots give s a := by
  induction a generalizing s with
  | stop => trivial
  | ask r _ ih =>
    refine ⟨?_, fun y ↦ ih y (many.2 y)⟩
    have ok := many.1
    cases r with
    | compromise => contradiction
    | _ => exact ok

theorem Multi.open_of (many : I.Multi k A roots) (give : U → P.PK → Prop) :
    I.OpenMulti k A roots give := FollowsRoots.open_of many give

theorem OpenAt.bounded {g : Option (Group U P)} (h : I.OpenAt k roots give g r)
    (room : boundary g ≤ q) : I.OpenAt k (fun p ↦ roots p ∧ p.op ≤ q) give g r := by
  cases r with
  | compromise => exact h
  | _ => simp only [OpenAt] at h ⊢; exact Admits.bounded h room

theorem FollowsOpen.bounded (many : I.FollowsOpen k roots give s a) {remaining : Nat}
    (limit : a.Within remaining) (room : boundary s.1 + remaining ≤ q + 1) :
    I.FollowsOpen k (fun p ↦ roots p ∧ p.op ≤ q) give s a := by
  induction a generalizing s remaining with
  | stop => trivial
  | ask r _ ih =>
    cases remaining with
    | zero => contradiction
    | succ _ =>
      have growth := I.plain_growth k s r
      exact ⟨many.1.bounded (by omega), fun y ↦ ih y (many.2 y) (limit y) (by omega)⟩

theorem OpenMulti.bounded (many : I.OpenMulti k A roots give) (queries : Game.QueryBound A q) :
    I.OpenMulti k A (fun p ↦ roots p ∧ p.op ≤ q) give := by
  apply FollowsOpen.bounded many (queries _)
  change 1 + q ≤ q + 1
  omega

theorem OpenAt.covered (ok : I.OpenAt k roots give s.1 r) (hist : Covered s.1 roots) :
    Covered (I.plain k s r).state.1 roots := by
  cases r with
  | compromise => exact hist
  | _ => exact I.plain_covered k hist ok

theorem FollowsOpen.script_roots {T : Type} (many : I.FollowsOpen k roots give s a)
    (hist : Covered s.1 roots) (j : Nat) (save : Transcript U → T) :
    (I.script k s j save a).All roots := by
  induction a generalizing s j save with
  | stop => trivial
  | ask r _ ih =>
    rw [script]
    apply Program.reading_all _ _ _ _ (fun _ hit ↦ I.read_covered k hist hit)
    exact fun y ↦ ih y (many.2 y) (many.1.covered hist) _ _

theorem OpenMulti.tree_roots (many : I.OpenMulti k A roots give) :
    (I.tree A k).All roots :=
  FollowsOpen.script_roots many (covered_none _) 0 id

theorem retained_eq (initial : I.initial = J.initial) (g : Option (Group U P)) (x : U) :
    I.retained g k x = J.retained g k x := by
  unfold retained
  rw [initial]

def Agrees (I J : Inputs U P) (give : U → P.PK → Prop) : Prop :=
  ∀ x ps, (∀ p ∈ ps, give x p) → I.compromise x ps = J.compromise x ps

theorem OpenAt.needs {g : Option (Group U P)} (ok : I.OpenAt k roots give g r)
    (initial : I.initial = J.initial)
    (patch : ∀ p, roots p → I.patch p.author p.op p.tree = J.patch p.author p.op p.tree)
    (held : I.Agrees J give) : I.Needs J k g r := by
  cases r with
  | compromise x =>
    rw [Needs, ← retained_eq initial]
    exact held _ _ ok
  | _ => exact needs_of_admits initial patch ok

theorem FollowsOpen.script_eq {T : Type} (many : I.FollowsOpen k roots give s a)
    (initial : I.initial = J.initial)
    (patch : ∀ p, roots p → I.patch p.author p.op p.tree = J.patch p.author p.op p.tree)
    (held : I.Agrees J give) (j : Nat) (save : Transcript U → T) :
    I.script k s j save a = J.script k s j save a := by
  induction a generalizing s j save with
  | stop => rfl
  | ask r _ ih =>
    have step := I.plain_eq J (s := s) (k := k) (many.1.needs initial patch held)
    rw [script, script]
    dsimp only
    rw [← step]
    exact congrArg _ <| funext fun z ↦ ih z (many.2 z) _ _

theorem OpenMulti.tree_eq (many : I.OpenMulti k A roots give)
    (initial : I.initial = J.initial)
    (patch : ∀ p, roots p → I.patch p.author p.op p.tree = J.patch p.author p.op p.tree)
    (held : I.Agrees J give) : I.tree A k = J.tree A k := by
  rw [tree, tree, ← initial]
  exact FollowsOpen.script_eq many initial patch held 0 id

end Proofs.BeeKEM.Security.Live.Public.Inputs
