module

public import Proofs.BeeKEM.Security.GeneralCoverage
public import Proofs.BeeKEM.Security.LayerShape

@[expose] public section

namespace Proofs.BeeKEM.Security.Covered

variable {U : Type} [DecidableEq U] {P : Suite} {t : Tree U P}
  {vs : List (Version P)} {accept : P.PK → Prop} {p : P.PK} {u x : U} {τ : Tape P}

theorem leaf_of_resolve (ok : Covered vs t)
    (closed : ∀ v ∈ vs, accept v.pk → ∀ k ∈ v.recipients, accept k)
    (seen : ∀ k ∈ t.resolve, accept k) (leaf : t.key x = some p) : accept p := by
  induction t with
  | leaf a b =>
    have eq : b = p := (by simpa [Tree.key] using leaf : x = a ∧ b = p).2
    exact eq ▸ seen _ (List.mem_singleton_self _)
  | node a b w ia ib =>
    have both : ∀ k ∈ a.resolve ++ b.resolve, accept k := by
      match w with
      | [v] =>
        obtain ⟨used, _, all⟩ := ok.2.2 v rfl
        exact fun k hk ↦ closed v used (seen _ (List.mem_singleton_self _)) k (all _ hk)
      | [] | _ :: _ :: _ => exact seen
    cases ha : a.key x with
    | none =>
      exact ib ok.2.1 (fun k hk ↦ both k (List.mem_append_right _ hk))
        (by simpa [Tree.key, ha] using leaf)
    | some q =>
      exact ia ok.1 (fun k hk ↦ both k (List.mem_append_left _ hk))
        (by simpa [Tree.key, ha] using leaf)
  | _ => contradiction

theorem leaf_of_peers (ok : Covered vs t) (perfect : t.Perfect)
    (closed : ∀ v ∈ vs, accept v.pk → ∀ k ∈ v.recipients, accept k)
    (peers : ∀ j < t.depth, ∀ k ∈ layerPeers t u τ j, accept k)
    (sender : t.Member u) (other : x ≠ u) (leaf : t.key x = some p) : accept p := by
  induction t with
  | leaf a b =>
    have own : u = a := by simpa [Tree.Member, Tree.key] using sender
    have eq : x = a := (by simpa [Tree.key] using leaf : x = a ∧ b = p).1
    exact (other (eq.trans own.symm)).elim
  | node a b w ia ib =>
    have top : ∀ k ∈ (siblingAt (a.node b w) u a.depth).resolve, accept k :=
      fun k hk ↦ peers a.depth (Nat.lt_succ_self _) k (Version.mem_targets _ hk)
    have eq := perfect.2.2
    obtain ⟨k, hk⟩ := sender
    cases au : a.key u with
    | none =>
      have bu : b.key u = some k := by simpa [Tree.key, au] using hk
      simp only [siblingAt, au, ↓reduceIte] at top
      cases ax : a.key x with
      | none =>
        refine ib ok.2.1 perfect.2.1 ?_ ⟨k, bu⟩ (by simpa [Tree.key, ax] using leaf)
        intro j lt r hr
        have ne : j ≠ a.depth := by omega
        exact peers j (by rw [Tree.depth, eq]; omega) r
          (by simpa [layerPeers, siblingAt, au, ne] using hr)
      | some q =>
        exact ok.1.leaf_of_resolve (x := x) closed top (by simpa [Tree.key, ax] using leaf)
    | some r =>
      simp only [siblingAt, au, reduceCtorEq, ↓reduceIte] at top
      cases ax : a.key x with
      | none =>
        exact ok.2.1.leaf_of_resolve (x := x) closed top (by simpa [Tree.key, ax] using leaf)
      | some q =>
        refine ia ok.1 perfect.1 ?_ ⟨r, au⟩ (by simpa [Tree.key, ax] using leaf)
        intro j lt v hv
        exact peers j (lt.trans (Nat.lt_succ_self _)) v
          (by simpa [layerPeers, siblingAt, au, lt.ne] using hv)
  | _ => contradiction

end Proofs.BeeKEM.Security.Covered
