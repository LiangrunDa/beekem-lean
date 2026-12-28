module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampTrack
public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanNext

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {all : View} {t b l r a d : Tree U P}
  {u x : U} {τ : Tape P} {v : Version P} {w : List (Version P)} {p q : P.PK}
  {M : Finset U} {ds : List P.PK}

namespace Track

variable {goal : P.PK}

theorem back (h : Track N all x p goal t) (idx : Indexed N all t) (fresh : SeparatedKeys N ops all)
    (personal : HasPersonal N all x p) (hq : q ∈ t.resolve)
    (route : Route (broadcasts N all) p q) (last : Route (broadcasts N all) q goal) :
    t.key x = some p :=
  Through.back h idx fresh (.personal fresh personal) personal hq route last

theorem outer (hl : Track N all x p goal l) (hr : Track N all x p goal r)
    (idx : Indexed N all (.node l r [v])) (fresh : SeparatedKeys N ops all)
    (cover : ∀ q ∈ v.recipients, Registered N all q ∨ Internal (broadcasts N all) q →
      q ∈ l.resolve ++ r.resolve) : Track N all x p goal (.node l r [v]) := by
  by_cases own : HasPersonal N all x p
  · refine Through.outer hl hr idx fresh (.personal fresh own) ?_ cover
    intro eq
    exact (fresh.different.separate p ⟨x,own⟩ ⟨v,(idx.covered.2.2 v rfl).1,eq⟩).elim
  exact absent own

theorem update (h : Track N all x p goal t) (fresh : SeparatedKeys N ops all)
    (mem : t.Member u) (pf : t.Perfect) (idx : Indexed N all (t.update K u τ))
    (dummy : ∀ j, 0 < j → j ≤ t.depth → ¬
      (Registered N all (τ.dummy j) ∨ Internal (broadcasts N all) (τ.dummy j))) :
    Track N all x p goal (t.update K u τ) := by
  by_cases own : HasPersonal N all x p
  · refine Through.update h fresh mem pf idx (.personal fresh own) ?_ dummy
    intro z _ known eq
    exact (fresh.different.separate p ⟨x,own⟩ ⟨z,known,eq⟩).elim
  exact absent own

theorem next {i : Nat} (h : Track N all x p goal (N.materialize (N.dag.past i)))
    (honest : N.Honest K ops all) (fresh : SeparatedKeys N ops all) (hi : i ∈ all)
    (past : N.dag.past i ⊆ all) : Track N all x p goal (N.materialize (N.dag.atEvent i)) := by
  by_cases own : HasPersonal N all x p
  · exact Through.next h honest fresh hi past (.personal fresh own)
  exact absent own

end Track

end Proofs.BeeKEM.Security
