module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoPacked

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

def room (u : U) (d : Nat) : Tree U P → Nat
  | .node a c w =>
    if a.depth < d then 2^d - occupied (.node a c w)
    else if a.key u = none then room u d c else room u d a
  | b => 2^d - occupied b

namespace room

theorem top (u : U) (le : t.depth ≤ d) : room u d t = 2^d - occupied t := by
  cases t with
  | node a _ _ => rw [room,ite_eq_left (show a.depth < d from le)]
  | _ => rfl

theorem full (pf : t.Perfect) (no : t.space ≠ true) (le : d ≤ t.depth) (u : U) :
    room u d t = 0 := by
  have tight : 2^t.depth ≤ occupied t := le_of_not_gt (mt (capacity pf).2.mpr no)
  induction t with
  | node a c w ia ic =>
    rw [Tree.depth] at le tight
    rw [room]
    split
    · rename_i lt
      exact Nat.sub_eq_zero_of_le ((Nat.pow_le_pow_right (by decide) le).trans tight)
    · rename_i low
      have la := le_of_not_gt low
      have lc := la.trans_eq pf.2.2
      simp only [Ne,Tree.space,Bool.or_eq_true,not_or] at no
      split
      · exact ic pf.2.1 no.2 lc (le_of_not_gt (mt (capacity pf.2.1).2.mpr no.2))
      · exact ia pf.1 no.1 la (le_of_not_gt (mt (capacity pf.1).2.mpr no.1))
  | _ =>
    rw [top u (by simp [Tree.depth])]
    exact Nat.sub_eq_zero_of_le ((Nat.pow_le_pow_right (by decide) le).trans tight)

theorem grow (live : t.key u ≠ none) (d : Nat) : room u d t.grow = room u d t := by
  rw [Tree.grow]
  split
  · rfl
  rw [room]
  split
  · rename_i lt
    rw [occupied,occupied_vacant,add_zero,top u lt.le]
  · rfl

theorem remove (t : Tree U P) (ne : u ≠ x) (d : Nat) :
    room u d (t.removeMember x) = room u d t := by
  induction t with
  | leaf => rw [Tree.removeMember]; split <;> rfl
  | node a c w ia ic =>
    rw [Tree.removeMember]
    split
    · rfl
    simp only [room,Tree.depth_remove,Tree.key_remove,ne,↓reduceIte,occupied,
      occupied_remove,ia,ic]
  | _ => rfl

omit [DecidableEq U] in
theorem used (k : P.PK) (t : Tree U P) : occupied (skeleton k t) = occupied t := by
  induction t <;> simp_all [skeleton,occupied]

theorem erase (k : P.PK) (t : Tree U P) (u : U) (d : Nat) :
    room u d (skeleton k t) = room u d t := by
  induction t with
  | node a c w ia ic =>
    simp only [skeleton,room,skeleton.depth,skeleton.key_none,ia,ic,occupied,used]
  | _ => rfl

end room

end Proofs.BeeKEM.Security.Proximity
