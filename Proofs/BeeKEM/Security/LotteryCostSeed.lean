module

public import Proofs.BeeKEM.Security.CoveringPad
public import Proofs.BeeKEM.Security.NeighborhoodCodes
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery

open CoveringArray (Seed)
open Neighborhood (Coord)

def coordinate (m q d : Nat) : Coord m q ⊕ Fin d ≃ Fin (m+1+(q+1)+d) :=
  (finSumFinEquiv.sumCongr (Equiv.refl (Fin d))).trans finSumFinEquiv

def seedEquiv (m q d : Nat) : Fin (2 ^ (m+1+(q+1)+d)) ≃ Seed (Coord m q) d :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (coordinate m q d).symm finTwoEquiv)

theorem seedEquiv_read {m q d : Nat} (r : Fin (2 ^ (m+1+(q+1)+d))) (a : Coord m q ⊕ Fin d) :
    seedEquiv m q d r a =
      finTwoEquiv ⟨r.val / 2 ^ (coordinate m q d a).val % 2, Nat.mod_lt _ (by decide)⟩ :=
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery
