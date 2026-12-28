module

public import Proofs.BeeKEM.Security.Active

@[expose] public section

namespace Proofs.BeeKEM.Security.Controller

variable {U Ω S R : Type} [DecidableEq U] {P : Suite} {n : Nat}

structure Numbered (D : Controller U Ω S R P n) (rank : S → Nat) : Prop where
  initial : ∀ k x, rank (D.init k x).1 ≤ 1
  present : ∀ s e, e ∈ (D.sample s).seen → 0 < e ∧ e < rank s
  unique : ∀ s u c v d e, D.index s u c = some e → D.index s v d = some e →
    (u, c) = (v, d)
  grow : ∀ k x s r, (∀ u c, r ≠ .challenge u c) → (∀ u c, r ≠ .reveal u c) →
    rank (D.step k x s r).state ≤ rank s + 1
  stable : ∀ k x s r, (∀ u c, r ≠ .challenge u c) → (∀ u c, r ≠ .reveal u c) →
    ∀ u c e, D.index s u c = some e → D.index (D.step k x s r).state u c = some e

end Proofs.BeeKEM.Security.Controller
