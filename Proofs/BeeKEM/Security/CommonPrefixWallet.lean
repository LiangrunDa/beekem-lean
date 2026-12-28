module

public import Proofs.BeeKEM.Security.CommonPrefixRow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

namespace Stock

variable (a : Stock P m q h)

def pair? : Address m q h → Option (Batch.Pair P)
  | .inl u => (a.start u).2.map fun sk ↦ ((a.start u).1, sk)
  | .inr (.inl _) => none
  | .inr (.inr (i,l)) => (a.earlier i).map fun v ↦ v.1 l

def wallet : Book P := (List.ofFn (code m q h).symm).filterMap a.pair?

end Stock

def window (mark : User m → Bool) (q d : Nat) : Mask m q :=
  ⟨mark, fun i ↦ decide (d ≤ i.val)⟩

variable (mark : User m → Bool) (d : Nat) (x : Draw P m q h)

theorem wallet_eq : (real mark d x).wallet = book (window mark q d) x := by
  unfold Stock.wallet book
  apply congrArg (fun f ↦ List.filterMap f (List.ofFn (code m q h).symm))
  funext a
  rcases a with u | ⟨i,l⟩ | ⟨i,l⟩
  · cases eq : mark u <;> simp [Stock.pair?, real, window, Mask.mark, eq, table, init]
  · rfl
  · by_cases lt : i.val < d
    · simp [Stock.pair?, real, window, Mask.mark, lt, not_le.mpr lt, readEpoch, focus]
    · simp [Stock.pair?, real, window, Mask.mark, lt, not_lt.mp lt]

theorem available (p : P.PK) :
    known (real mark d x).wallet p = true ↔
      (∃ u, mark u = false ∧ table x (init u) = p) ∨
        ∃ (i : Slot q) (l : Fin h), i.val < d ∧ table x (focus i l) = p := by
  rw [wallet_eq, known_iff]
  constructor
  · rintro ⟨u | ⟨i,l⟩ | ⟨i,l⟩, ok, eq⟩
    · exact .inl ⟨u,ok,eq⟩
    · exact (Bool.false_ne_true ok.symm).elim
    · exact .inr ⟨i,l,by simpa [Mask.mark, window] using ok,eq⟩
  · rintro (⟨u,ok,eq⟩ | ⟨i,l,lt,eq⟩)
    · exact ⟨init u,ok,eq⟩
    · exact ⟨focus i l,by simp [Mask.mark, focus, window, lt],eq⟩

theorem disclose {K : Keys P} (v : Wide.Valid K x) (fill : P.SK) (ps : List P.PK)
    (ok : ps.all (known (real mark d x).wallet) = true) :
    ps.map (fun p ↦ (p, Select.lookup fill (real mark d x).wallet p)) =
      ps.map (fun p ↦ (p, K.sk p)) := by
  rw [wallet_eq] at ok ⊢
  apply List.map_congr_left
  intro p mem
  exact congrArg (Prod.mk p) (Select.lookup_eq _ _ v (List.all_eq_true.mp ok p mem))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
