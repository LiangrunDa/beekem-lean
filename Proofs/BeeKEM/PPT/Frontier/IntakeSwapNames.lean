module

public import Proofs.BeeKEM.PPT.Frontier.IntakeSwap

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open Live.Phase.Learning.Meter (Generator)

variable {α ι : Type} {N : Nat}

def exchangeAlong (e : ι ≃ Fin N) (cut : Fin N → Bool)
    (p : (ι → α) × (Fin N → α)) : (ι → α) × (Fin N → α) :=
  let v := exchange cut (p.1 ∘ e.symm,p.2)
  (v.1 ∘ e,v.2)

def exchangeAlongSucc (e : ι ≃ Fin N) (cut : Fin N → Bool)
    (p : (ι → α) × (Fin (N+1) → α)) : (ι → α) × (Fin (N+1) → α) :=
  let v := exchangeSucc cut (p.1 ∘ e.symm,p.2)
  (v.1 ∘ e,v.2)

private theorem array_symm (G : Generator α) (e : ι ≃ Fin N) (s : Fin (G.array e).width) :
    (G.array e).get s ∘ e.symm = (G.vector N).get s := by
  rw [Equiv.comp_symm_eq]
  rfl

theorem swap_array_get (G : Generator α) (e : ι ≃ Fin N) (cut : Fin N → Bool)
    (p : Fin (G.array e).width × Fin (G.vector N).width) :
    let t := swapEquiv G cut p
    ((G.array e).get t.1,(G.vector N).get t.2) =
      exchangeAlong e cut ((G.array e).get p.1,(G.vector N).get p.2) := by
  simp only [exchangeAlong,array_symm]
  exact congrArg (fun v : (Fin N → α) × (Fin N → α) ↦ (v.1 ∘ e,v.2)) (swap_get G cut p)

theorem swap_arraySucc_get (G : Generator α) (e : ι ≃ Fin N) (cut : Fin N → Bool)
    (p : Fin (G.array e).width × Fin (G.vector (N+1)).width) :
    let t := swapSuccEquiv G cut p
    ((G.array e).get t.1,(G.vector (N+1)).get t.2) =
      exchangeAlongSucc e cut ((G.array e).get p.1,(G.vector (N+1)).get p.2) := by
  simp only [exchangeAlongSucc,array_symm]
  exact congrArg (fun v : (Fin N → α) × (Fin (N+1) → α) ↦ (v.1 ∘ e,v.2)) (swapSucc_get G cut p)

theorem get_first_vector {β : Type} (G : Generator (α × β)) (N : Nat)
    (i : Fin (G.vector N).width) :
    (G.first.vector N).get i = Prod.fst ∘ (G.vector N).get i := by
  refine (G.first.array_value (Equiv.refl (Fin N)) i).trans ?_
  exact (congrArg (fun v : Fin N → α × β ↦ Prod.fst ∘ v)
    (G.array_value (Equiv.refl (Fin N)) i)).symm

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
