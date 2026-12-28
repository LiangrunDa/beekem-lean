module

public import Proofs.BeeKEM.Security.RawLayer
public import Proofs.BeeKEM.Security.GeneralPinned

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public.Layer

open IdealSecret SingleChallenge

variable {U Ω T V : Type} {P : Suite} {n : Nat}

variable [DecidableEq U] {I J : Inputs U P} {f g : Root U P → Bits n}
    {o : Nat} {s : State U P} {b : Group U P} {u : U}
    (k j : Nat) (save : Transcript U → T) (next : Controller.Reply n (Reply U P) → Branch U P n)

theorem after_same_value (I : Inputs U P) (state : s.1 = some b)
    (ok : ((b.tree u).key u).isSome = true)
    (outside : ∀ p, Aside o p → f p = g p) (rank : b.rank = o)
    (same : f ⟨u,b.rank,b.tree u⟩ = g ⟨u,b.rank,b.tree u⟩) :
    let t := I.script k s j save (.ask (.update u) next)
    t.fill f = t.fill g := by
  let a := I.plain k s (.update u)
  let y : Controller.Reply n (Reply U P) := .inl (I.process k s.1 (.update u)).reply
  let v := fun t : Transcript U ↦ save (t.record (.update u) a)
  have many := unrestricted I k s (.ask (.update u) next)
  have all := (many.after_update state ok y (j + (Request.update u).cost) v).2
  apply all.fill_eq
  intro p pin
  by_cases eq : p.op = o
  · rw [pin (eq.trans rank.symm), same]
  · exact outside p eq

theorem after_same_patch (state : s.1 = some b)
    (ok : ((b.tree u).key u).isSome = true) (rank : b.rank = o)
    (initial : I.initial = J.initial) (held : I.compromise = J.compromise)
    (outside : ∀ p : Root U P, Aside o p →
      I.patch p.author p.op p.tree = J.patch p.author p.op p.tree)
    (same : I.patch u b.rank (b.tree u) = J.patch u b.rank (b.tree u)) :
    I.script k s j save (.ask (.update u) next) =
      J.script k s j save (.ask (.update u) next) := by
  have need : I.Needs J k s.1 (.update u) := by
    rw [state]
    exact fun _ ↦ same
  have eq := I.plain_eq J (s := s) need
  have many := unrestricted I k s (.ask (.update u) next)
  rw [Inputs.script, Inputs.script]
  dsimp only
  rw [← eq]
  apply congrArg _
  funext y
  have tail := (many.after_update state ok y 0 id).1
  exact tail.script_eq initial (fun p h ↦ outside p (fun bad ↦ h.2.ne' (bad.trans rank.symm)))
    (fun a ps _ ↦ by rw [held]) _ _

end Proofs.BeeKEM.Security.Live.Public.Layer
