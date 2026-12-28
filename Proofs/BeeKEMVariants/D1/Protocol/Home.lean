module

public import Proofs.BeeKEMVariants.D1.Protocol.PermitCost

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Home

open Security

variable {U : Type} [DecidableEq U] {g : History U} {s : Ledger.State U} {a x : U}
    {c d : U → Permit.Home U}

theorem last_unique {u v : Option Permit.Stamp} (p : Permit.Last g a x u)
    (q : Permit.Last g a x v) : u = v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some _ =>
      obtain ⟨i,hi,e,_⟩ := q
      exact (p i hi e).elim
  | some _ =>
    obtain ⟨i,hi,e,slot,latest⟩ := p
    cases v with
    | none => exact (q i hi e).elim
    | some _ =>
      obtain ⟨j,hj,f,same,last⟩ := q
      have eq : i = j := by
        by_contra ne
        have ji := g.dag.ranked ((latest j hj f).resolve_left (Ne.symm ne))
        have ij := g.dag.ranked ((last i hi e).resolve_left ne)
        exact (lt_asymm ji ij)
      rw [slot,eq,same]

theorem valid_unique (p : Permit.Valid s c) (q : Permit.Valid s d) : c = d := by
  funext u
  have h := p.fits u
  have k := q.fits u
  have slots : (c u).last = (d u).last := funext fun y ↦ last_unique (h.last y) (k.last y)
  change Permit.Home.mk (c u).first (c u).pending (c u).tally (c u).last =
    Permit.Home.mk (d u).first (d u).pending (d u).tally (d u).last
  rw [h.first, k.first, h.pending, k.pending, h.tally, k.tally, slots]

theorem snoc {rs : List (Request U)} {r : Request U} {v : Option (Permit.Receipt U)}
    (f : Permit.Follows s c rs d)
    (a : Permit.Supplied (Ledger.run s rs).hist v (Ledger.plan (Ledger.run s rs) r)) :
    Permit.Follows s c (rs ++ [r]) (Permit.advance d v (Ledger.plan (Ledger.run s rs) r)) := by
  induction f with
  | nil => exact .cons a (.nil _ _)
  | cons h _ ih => exact .cons h (ih a)

def feed (h : History U) (homes : U → Permit.Home U) :
    Ledger.Decision U → Option (Permit.Receipt U)
  | .receive y i =>
    if h.dag.past i ⊆ h.inbox y then
      some (Permit.single y (Permit.packet h i) (Permit.expected h homes y y))
    else
      let missing := (h.dag.atEvent i \ h.inbox y).sort (· ≤ ·)
      some ⟨h.event i, Policy.active h.dag h.event (Permit.merged h y i) y, missing.map h.event⟩
  | _ => none

theorem feed_ok (st : Ledger.State U) (homes : U → Permit.Home U) (r : Request U) :
    Permit.Supplied st.hist (feed st.hist homes (Ledger.plan st r)) (Ledger.plan st r) := by
  cases hit : Ledger.plan st r with
  | receive y i =>
    obtain ⟨_,_,known,out,_⟩ := Ledger.receive_origin hit
    rw [feed]
    split
    · exact Permit.supply_single known out ‹_› homes
    exact ⟨_,⟨Finset.sort_nodup _ _,by simp⟩,rfl⟩
  | _ => trivial

end Proofs.BeeKEM.Variants.C1.Home
