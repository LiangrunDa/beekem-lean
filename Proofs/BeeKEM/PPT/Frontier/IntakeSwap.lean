module

public import Proofs.BeeKEM.PPT.Frontier.NoticeFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open Live.Phase.Learning.Meter (Generator)

variable {α : Type}

def exchange {N : Nat} (cut : Fin N → Bool) (p : (Fin N → α) × (Fin N → α)) :
    (Fin N → α) × (Fin N → α) :=
  (fun i ↦ if cut i then p.2 i else p.1 i, fun i ↦ if cut i then p.1 i else p.2 i)

def exchangeSucc {N : Nat} (cut : Fin N → Bool) (p : (Fin N → α) × (Fin (N+1) → α)) :
    (Fin N → α) × (Fin (N+1) → α) :=
  (fun i ↦ if cut i then p.2 i.succ else p.1 i,
    Fin.cons (p.2 0) (fun i ↦ if cut i then p.1 i else p.2 i.succ))

theorem exchange_twice {N : Nat} (cut : Fin N → Bool) :
    Function.Involutive (exchange (α := α) cut) := by
  intro p
  apply Prod.ext <;> funext i <;> cases h : cut i <;> simp [exchange,h]

theorem exchangeSucc_twice {N : Nat} (cut : Fin N → Bool) :
    Function.Involutive (exchangeSucc (α := α) cut) := by
  intro p
  apply Prod.ext
  · funext i
    cases h : cut i <;> simp [exchangeSucc,h]
  · funext j
    cases j using Fin.cases with
    | zero => simp [exchangeSucc]
    | succ i => cases h : cut i <;> simp [exchangeSucc,h]

def seedDigits (G : Generator α) (N : Nat) :
    Fin (G.vector N).width ≃ (Fin N → Fin G.width) :=
  Generator.unpack G.width (Equiv.refl (Fin N))

private theorem get_seedDigits (G : Generator α) {N : Nat} (i : Fin (G.vector N).width) :
    (G.vector N).get i = fun j ↦ G.get (seedDigits G N i j) :=
  G.array_value (Equiv.refl (Fin N)) i

def seedPerm (G : Generator α) {M N : Nat}
    (f : (Fin M → Fin G.width) × (Fin N → Fin G.width) →
      (Fin M → Fin G.width) × (Fin N → Fin G.width)) (inv : Function.Involutive f) :
    Equiv.Perm (Fin (G.vector M).width × Fin (G.vector N).width) :=
  let E := (seedDigits G M).prodCongr (seedDigits G N)
  E.trans ((Equiv.mk f f inv inv).trans E.symm)

private theorem seedPerm_get (G : Generator α) {M N : Nat}
    (f : (Fin M → Fin G.width) × (Fin N → Fin G.width) →
      (Fin M → Fin G.width) × (Fin N → Fin G.width)) (inv : Function.Involutive f)
    (p : Fin (G.vector M).width × Fin (G.vector N).width) :
    let t := seedPerm G f inv p
    let y := f (seedDigits G M p.1, seedDigits G N p.2)
    ((G.vector M).get t.1, (G.vector N).get t.2) =
      (fun i ↦ G.get (y.1 i), fun j ↦ G.get (y.2 j)) := by
  intro t y
  change ((G.vector M).get ((seedDigits G M).symm y.1),
      (G.vector N).get ((seedDigits G N).symm y.2)) = _
  simp only [get_seedDigits,Equiv.apply_symm_apply]

def swapEquiv (G : Generator α) {N : Nat} (cut : Fin N → Bool) :
    (Fin (G.vector N).width × Fin (G.vector N).width) ≃
    (Fin (G.vector N).width × Fin (G.vector N).width) :=
  seedPerm G (exchange cut) (exchange_twice cut)

theorem swap_get (G : Generator α) {N : Nat} (cut : Fin N → Bool)
    (p : Fin (G.vector N).width × Fin (G.vector N).width) :
    let t := swapEquiv G cut p
    ((G.vector N).get t.1, (G.vector N).get t.2) =
      exchange cut ((G.vector N).get p.1, (G.vector N).get p.2) := by
  refine (seedPerm_get G (exchange cut) (exchange_twice cut) p).trans ?_
  apply Prod.ext <;> funext i <;> cases h : cut i <;> simp [exchange,get_seedDigits,h]

def swapSuccEquiv (G : Generator α) {N : Nat} (cut : Fin N → Bool) :
    (Fin (G.vector N).width × Fin (G.vector (N+1)).width) ≃
    (Fin (G.vector N).width × Fin (G.vector (N+1)).width) :=
  seedPerm G (exchangeSucc cut) (exchangeSucc_twice cut)

theorem swapSucc_get (G : Generator α) {N : Nat} (cut : Fin N → Bool)
    (p : Fin (G.vector N).width × Fin (G.vector (N+1)).width) :
    let t := swapSuccEquiv G cut p
    ((G.vector N).get t.1, (G.vector (N+1)).get t.2) =
      exchangeSucc cut ((G.vector N).get p.1, (G.vector (N+1)).get p.2) := by
  refine (seedPerm_get G (exchangeSucc cut) (exchangeSucc_twice cut) p).trans ?_
  apply Prod.ext
  · funext i
    cases h : cut i <;> simp [exchangeSucc,get_seedDigits,h]
  · funext j
    cases j using Fin.cases with
    | zero => simp [exchangeSucc,get_seedDigits]
    | succ i => cases h : cut i <;> simp [exchangeSucc,get_seedDigits,h]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
