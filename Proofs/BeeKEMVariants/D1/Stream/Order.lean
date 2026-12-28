module

public import Proofs.BeeKEMVariants.D1.Stream.Allocation

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Fan

open Security

variable {U Sig : Type} [LinearOrder U] (fee : Note U Sig → ℕ) (sign : Sign U Sig)
    (y : U) (s : Ledger.State U) (q : State U Sig)

variable {i : ℕ} {r : Request U} {rs : List (Request U)}

def OrderedAt (h : History U) (i : ℕ) : Prop :=
  ∀ j ∈ h.seen, j ∈ h.dag.atEvent i ∨ i ∈ h.dag.atEvent j

theorem ordered_charge (ord : OrderedAt (Ledger.run s (r :: rs)).hist i) :
    charge fee sign y i s q r = 0 := by
  unfold charge
  split
  · rename_i touch
    have same : (Trace.advance sign y s r q).files = q.files := by
      by_contra diff
      obtain ⟨j,recv,charged⟩ := Trace.charged diff
      have eq : j = i := by simpa only [Trace.touch,recv,↓reduceIte,Option.some.injEq] using touch
      subst j
      have seen := (Ledger.receive_origin recv).2.2.1
      have fresh := (Ledger.receive_origin recv).2.2.2.1
      have ext := Ledger.run_extends s (r :: rs)
      have sub : s.hist.inbox y ⊆ s.hist.dag.past i := by
        intro k hk
        have old := s.hist.sub y hk
        rcases ord k (ext.seen old) with left | right
        · rw [ext.atEvent seen] at left
          exact (Finset.mem_insert.mp left).resolve_left (by rintro rfl;exact fresh hk)
        rw [ext.atEvent old] at right
        exact (fresh (s.hist.dag.event_subset (s.hist.localClosed y) hk right)).elim
      simp [Trace.charge,recv,concurrent,sub] at charged
    rw [same,Nat.sub_self]
  exact rfl

theorem ordered_bill (ord : OrderedAt (Ledger.run s rs).hist i) :
    bill fee sign y i s q rs = 0 := by
  induction rs generalizing s q with
  | nil => rfl
  | cons r rs ih =>
    rw [bill,ordered_charge fee sign y s q ord,Nat.zero_add]
    exact ih _ _ ord

theorem ordered_total [Fintype U] (anchor : U)
    (ord : OrderedAt (Ledger.run (Ledger.init anchor) rs).hist i) :
    total fee sign anchor i rs = 0 :=
  Finset.sum_eq_zero (fun u _ ↦ ordered_bill fee sign u _ _ ord)

end Proofs.BeeKEM.Variants.C1.Head.Fan
