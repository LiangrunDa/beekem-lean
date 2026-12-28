module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampNext
public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanLocate

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all : View} {b t l r : Tree U P} {u x : U} {d : Nat}
    {m : Patch P} {ds : List P.PK} {M : Finset U}
    {v : Version P} {p : P.PK}

namespace Track

variable {goal : P.PK}

theorem locate (src : Track N all x p goal (b.install u m))
    (pf : b.Perfect) (uniq : b.Unique) (mem : b.Member u) (len : m.layers.length = b.depth)
    (atD : m.layers.reverse[d]? = some v) (own : HasPersonal N all x p)
    (path : Route (broadcasts N all) p v.pk) (last : Route (broadcasts N all) v.pk goal) :
    Together u x (d+1) b ∧ (b.install u m).key x = some p :=
  Through.locate src pf uniq mem len atD own path last

end Track

end Proofs.BeeKEM.Security
