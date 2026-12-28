module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedPrice
public import Proofs.BeeKEMVariants.D1.Tables.MaintainedSupply

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {z : Site M} {a : Item M} {is : List Nat}

variable {as : List (Item M)}

def Site.accept (z : Site M) (x : Fin M) : List (Item M) → Site M
  | [a] => z.single x a
  | as => z.batch x as

def acceptFrames (z : Site M) (x : Fin M) : List (Item M) → Nat
  | [a] => singleFrames z a
  | as => batchFrames z x as

def people (g : Variants.C1.History (Fin M)) (x : Fin M) :=
  (Roster.roster g (g.inbox x)).card

def receiveBound (g : Variants.C1.History (Fin M)) (x : Fin M) (i : Nat) :=
  let n := people (g.receive x i) x
  if g.dag.past i ⊆ g.inbox x then
    ceiling (people g x) n (splitAtEvent g (g.inbox x) i)
  else repair n (gap g x i).card

theorem batch_mode (z : Site M) (x : Fin M) (many : 2 ≤ as.length) :
    z.accept x as = z.batch x as ∧ acceptFrames z x as = batchFrames z x as := by
  match as with
  | [] | [_] => simp at many
  | _::_::_ => exact ⟨rfl,rfl⟩

theorem Good.accept (ok : Good z g (g.inbox x) x f)
    (known : i ∈ g.seen) (fresh : i ∉ g.inbox x) (supply : Supply g x i f as) :
    let w := g.receive x i
    let next := z.accept x as
    Good next w (w.inbox x) x f ∧ next.capacity = max z.capacity (people w x) ∧
      acceptFrames z x as ≤ receiveBound g x i := by
  by_cases ready : g.dag.past i ⊆ g.inbox x
  · rw [supply.single fresh ready]
    have result := ok.receive known fresh ready
    refine ⟨result.1,result.2,?_⟩
    rw [receiveBound,ite_eq_left ready]
    exact (ok.arrival_charge known fresh ready).2
  have many := supply.more fresh ready
  obtain ⟨is,chain,as_eq,count⟩ := supply.chain known
  obtain ⟨step,cost⟩ := batch_mode z x many
  dsimp only
  rw [step,cost,receiveBound,ite_eq_right ready,as_eq]
  obtain ⟨valid,cap,_,_,fees⟩ := ok.batch chain
  rw [count] at fees
  exact ⟨valid.stable (g.receive_extends x i) ((g.receive x i).sub x),cap,fees⟩

theorem Good.le_capacity (ok : Good z g (g.inbox x) x f) : people g x ≤ z.capacity := by
  have le := ok.ready.pool.past.exact.1.le
  rw [length_rows] at le
  exact le

end BeeKEMVariants.Dynamic.Maintained
