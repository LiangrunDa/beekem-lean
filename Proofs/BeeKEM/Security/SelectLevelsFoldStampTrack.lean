module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanTrack

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {all : View} {t b l r a d : Tree U P}
  {u x : U} {τ : Tape P} {v : Version P} {w : List (Version P)} {p q : P.PK}
  {M : Finset U} {ds : List P.PK}

def Track (N : Network U P) (all : View) (x : U) (p goal : P.PK) : Tree U P → Prop :=
  Through N all x p p goal

namespace Track

variable {goal : P.PK}

theorem absent (no : ¬ HasPersonal N all x p) : Track N all x p goal t := by
  induction t with
  | node _ _ _ left right => exact ⟨left,right,fun _ _ own ↦ (no own).elim⟩
  | _ => trivial

theorem blank (hl : Track N all x p goal l) (hr : Track N all x p goal r) :
    Track N all x p goal (.node l r []) :=
  Through.blank hl hr

theorem vacant (n : Nat) : Track N all x p goal (Tree.vacant n) :=
  Through.vacant n

theorem grow (h : Track N all x p goal t) : Track N all x p goal t.grow :=
  Through.grow h

theorem fill (h : Track N all x p goal t) (y : U) (k : P.PK) : Track N all x p goal (t.fill y k) :=
  Through.fill h y k

theorem add (h : Track N all x p goal t) (y : U) (k : P.PK) : Track N all x p goal (t.addMember y k) :=
  Through.add h y k

theorem remove (h : Track N all x p goal t) (y : U) : Track N all x p goal (t.removeMember y) :=
  Through.remove h y

theorem reblank (h : Track N all x p goal t) (xs : List U) : Track N all x p goal (Batch.reblank t xs) :=
  Through.reblank h xs

theorem finish (h : Track N all x p goal t) : Track N all x p goal (Batch.finish t) :=
  Through.finish h

theorem swept (h : Track N all x p goal t) (M : Finset U) : Track N all x p goal (sweep M t) :=
  Through.swept h M

theorem splice_empty (h : Track N all x p goal t) (u : U) (k : P.PK) (ds : List P.PK) :
    Track N all x p goal (t.splice u ⟨k, []⟩ ds) :=
  Through.splice_empty h u k ds

end Track

end Proofs.BeeKEM.Security
