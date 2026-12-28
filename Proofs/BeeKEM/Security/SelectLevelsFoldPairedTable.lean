module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPairedOrders

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Separator.Paired

open Finset
open Storage.Personal (ways ways_eq prefixes)

variable {m q L : Nat}

abbrev Pair (m q : Nat) := Row m × Row q

def Splits (f : Pair m q) (d : Problem m q) :=
  (d.1.1 ⊆ f.1 ∧ Disjoint f.1 d.1.2) ∧ (d.2.1 ⊆ f.2 ∧ Disjoint f.2 d.2.2)

def width (m q L : Nat) := L * bits m q * ((m+2)*(q+2))

noncomputable def list (m q L : Nat) (j : Fin (width m q L)) : Pair m q :=
  let a : Fin (L * bits m q) × Fin ((m+2)*(q+2)) := finProdFinEquiv.symm j
  let r := (hit m q L).choose a.1
  let b : Fin (m+2) × Fin (q+2) := finProdFinEquiv.symm a.2
  (first r.1 b.1.val,first r.2 b.2.val)

theorem universal {d : Problem m q} (ok : Fits L d) :
    ∃ j, Splits (list m q L j) d := by
  obtain ⟨i,yes⟩ := (hit m q L).choose_spec d ok
  obtain ⟨x,y⟩ := mem_product.mp yes
  obtain ⟨a,inc⟩ := prefixes ok.1 x
  obtain ⟨b,sub⟩ := prefixes ok.2.1 y
  refine ⟨finProdFinEquiv (i,finProdFinEquiv (a,b)),?_⟩
  simp only [list,Splits,Equiv.symm_apply_apply]
  exact ⟨inc,sub⟩

theorem poly {m q L : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pL : PolyBound L) : PolyBound (fun z ↦ width (m z) (q z) (L z)) := by
  have a := pm.add (PolyBound.const 1)
  have b := pq.add (PolyBound.const 1)
  have size := ((a.add a).add (b.add b)).add (PolyBound.const 1)
  exact (pL.mul size).mul ((pm.add (PolyBound.const 2)).mul (pq.add (PolyBound.const 2)))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Separator.Paired
