module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampLocate
public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanMerge

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all : View} {b t l r : Tree U P} {u x : U} {d : Nat}
    {m : Patch P} {ds : List P.PK} {M : Finset U}
    {v : Version P} {p : P.PK}

namespace Track

variable {goal : P.PK}

def Supports (N : Network U P) (all : View) (x : U) (p goal : P.PK) (M : Finset U)
    (t : Tree U P) (test : Prop) (v : Version P) : Prop :=
  Through.Supports N all x p p goal M t test v

theorem Supports.move {A B : Prop} (h : Supports N all x p goal M t A v)
    (carry : A → B) (key : ∀ q, b.key x = some q → t.key x = some q) :
    Supports N all x p goal M b B v :=
  Through.Supports.move h carry key

theorem merge {w : List (Version P)}
    (hl : Track N all x p goal (sweep M l)) (hr : Track N all x p goal (sweep M r))
    (dst : Indexed N all (Tree.mergeNode l r w ds (some v)))
    (ready : Supports N all x p goal M (Tree.mergeNode l r w ds (some v)) (Shared M u x d t) v)
    (keep : ∀ a, t.key a ≠ none → (l.node r []).key a ≠ none) :
    Track N all x p goal (sweep M (Tree.mergeNode l r w ds (some v))) :=
  Through.merge hl hr dst ready keep

theorem merge_at {w : List (Version P)} {z : Option (Version P)}
    (hl : Track N all x p goal (sweep M l)) (hr : Track N all x p goal (sweep M r))
    (dst : Indexed N all (Tree.mergeNode l r w ds z))
    (src : ∀ v, z = some v →
      Supports N all x p goal M (Tree.mergeNode l r w ds z) (Shared M u x d t) v)
    (keep : ∀ a, t.key a ≠ none → (l.node r []).key a ≠ none) :
    Track N all x p goal (sweep M (Tree.mergeNode l r w ds z)) :=
  Through.merge_at hl hr dst src keep

end Track

end Proofs.BeeKEM.Security
