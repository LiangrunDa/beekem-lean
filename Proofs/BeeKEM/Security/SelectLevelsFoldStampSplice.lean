module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampMerge
public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanSplice

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all : View} {b t l r : Tree U P} {u x : U} {d : Nat}
    {m : Patch P} {ds : List P.PK} {M : Finset U}
    {v : Version P} {p : P.PK}

namespace Track

variable {goal : P.PK}

theorem splice_located (h : Track N all x p goal (sweep M t))
    (dst : Indexed N all (t.splice u m ds)) (pt : t.Perfect) (uniq : t.Unique)
    (layers : ∀ j < t.depth, ∀ v, m.layers.reverse[j]? = some v →
      Supports N all x p goal M (t.splice u m ds) (Shared M u x (j+1) t) v) :
    Track N all x p goal (sweep M (t.splice u m ds)) :=
  Through.splice_located h dst pt uniq layers

theorem splice (h : Track N all x p goal (sweep M t))
    (src : Track N all x p goal (b.install u m)) (dst : Indexed N all (t.splice u m ds))
    (pf : b.Perfect) (unique : b.Unique) (pt : t.Perfect) (uniq : t.Unique)
    (mem : b.Member u) (len : m.layers.length = b.depth)
    (carry : (b.install u m).key x = some p →
      (∃ z ∈ m.layers, Route (broadcasts N all) z.pk goal) → ∀ d, Together u x d b → Shared M u x d t)
    (agree : (b.install u m).key x = some p → x ∉ M → ∀ v ∈ m.layers, ∀ q,
      (t.splice u m ds).key x = some q → Route (broadcasts N all) q v.pk → p = q) :
    Track N all x p goal (sweep M (t.splice u m ds)) := by
  refine Through.splice h src dst pf unique pt uniq mem len ?_ agree
  rintro leaf ⟨z,hz,_,route⟩
  exact carry leaf ⟨z,hz,route⟩

end Track

end Proofs.BeeKEM.Security
