module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

variable {d k s q L : ℕ} {A V : Type}

abbrev Bits (d : ℕ) := Fin d → Bool
abbrev Row (d k : ℕ) := Fin k → Fin d

structure Layout (d k s q : ℕ) (A V : Type) where
  base : A → V
  after : Bits d → A → V
  writes : Bits d → Finset A
  small : ∀ y, (writes y).card ≤ s
  old : ∀ y a, a ∉ writes y → after y a = base a
  reads : Bits d → Row d k → Finset A
  short : ∀ y f, (reads y f).card ≤ q
  agree : ∀ y f z, (∀ a ∈ reads y f, after y a = after z a) →
    ∀ j : Fin k, y (f j) = z (f j)

end BeeKEMVariants.Dynamic.Probe
