module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryBits

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory

structure Entry where
  key : Bits
  id : Nat

inductive Tree where
  | tip (e : Entry)
  | fork (sample : Entry) (i : Nat) (left right : Tree)

namespace Tree

def Has : Tree → Entry → Prop
  | .tip x, e => e = x
  | .fork _ _ l r, e => l.Has e ∨ r.Has e

def leaves : Tree → Nat
  | .tip _ => 1
  | .fork _ _ l r => l.leaves + r.leaves

def branches : Tree → Nat
  | .tip _ => 0
  | .fork _ _ l r => l.branches + r.branches + 1

def bits : Tree → Nat
  | .tip e => e.key.size
  | .fork _ _ l r => l.bits + r.bits

theorem branches_eq (t : Tree) : t.branches + 1 = t.leaves := by
  induction t with
  | tip e => rfl
  | fork _ _ _ _ ihl ihr => rw [leaves,branches]; omega

def Side (parent : Entry) (i : Nat) (b : Bool) (t : Tree) : Prop :=
  ∀ e, t.Has e → Agree e.key parent.key i ∧ bit e.key i = b

inductive Good : Nat → Tree → Prop
  | tip {lo e} (room : lo ≤ span e.key) : Good lo (.tip e)
  | fork {lo p i l r}
      (base : lo ≤ i) (sample : l.Has p ∨ r.Has p)
      (left : Side p i false l) (right : Side p i true r)
      (below : Good (i+1) l) (above : Good (i+1) r) : Good lo (.fork p i l r)

variable {t l r : Tree} {lo i j : Nat} {x e p : Entry} {q : Bits}

theorem Good.length (h : Good lo t) (mem : t.Has e) : lo ≤ span e.key := by
  induction h with
  | tip room =>
    unfold Has at mem
    exact mem.symm ▸ room
  | fork base _ _ _ _ _ ihl ihr =>
    rcases (show _ ∨ _ from mem) with hl | hr
    · have := ihl hl
      omega
    have := ihr hr
    omega

theorem Good.weaken (h : Good lo t) (lt : j ≤ lo) : Good j t := by
  cases h with
  | tip room => exact .tip (lt.trans room)
  | fork base sample left right below above =>
    exact .fork (lt.trans base) sample left right below above

theorem Good.earlier (h : Good lo t) (pivot : j < lo)
    (a : t.Has x) (b : t.Has e) : Agree x.key e.key j ∧ bit x.key j = bit e.key j := by
  cases h with
  | tip =>
    simp only [Has] at a b
    exact ⟨fun _ _ ↦ by rw [a,b], by rw [a,b]⟩
  | @fork _ p i l r base _ left right _ _ =>
    have all : ∀ u : Entry, (Tree.fork p i l r).Has u → Agree u.key p.key i := by
      intro u hu
      exact hu.elim (fun m ↦ (left _ m).1) (fun m ↦ (right _ m).1)
    have eq := (all _ a).trans (all _ b).symm
    exact ⟨eq.mono (by omega),eq j (by omega)⟩

def candidate (q : Bits) : Tree → Entry × Nat
  | .tip e => (e,1)
  | .fork p i l r =>
    if i < span q then
      let out := if bit q i then candidate q r else candidate q l
      (out.1,out.2+1)
    else (p,1)

theorem candidate_mem (h : Good lo t) (q : Bits) : t.Has (candidate q t).1 := by
  induction h with
  | tip => rfl
  | fork _ sample _ _ _ _ ihl ihr =>
    simp only [candidate,Has]
    split
    · split
      · exact .inr ihr
      exact .inl ihl
    exact sample

theorem candidate_hit (h : Good lo t) (mem : t.Has e) : (candidate e.key t).1 = e := by
  induction h with
  | tip => exact mem.symm
  | @fork _ p i l r _ _ left right below above ihl ihr =>
    rw [candidate]
    rcases (show l.Has e ∨ r.Has e from mem) with hl | hr
    · have room : i < span e.key := below.length hl
      simp only [room, ite_true, (left _ hl).2, Bool.false_eq_true, ite_false, ihl hl]
    · have room : i < span e.key := above.length hr
      simp only [room, ite_true, (right _ hr).2, ihr hr]

theorem candidate_cost (h : Good lo t) (room : lo ≤ span q) :
    (candidate q t).2 + lo ≤ span q + 1 := by
  induction h with
  | tip => simp only [candidate]; omega
  | @fork _ p i l r base _ _ _ _ _ ihl ihr =>
    rw [candidate]
    split
    · rename_i short
      have hl := ihl short
      have hr := ihr short
      split <;> dsimp only <;> omega
    dsimp only
    omega

def find (q : Bits) (t : Tree) : Option Nat × Nat :=
  let e := candidate q t
  let cmp := compareBits q e.1.key
  (if cmp.1 = span q then some e.1.id else none,e.2 + cmp.2 + 1)

theorem find_iff (h : Good lo t) (q : Bits) (id : Nat) :
    (find q t).1 = some id ↔ t.Has ⟨q,id⟩ := by
  obtain ⟨_, ⟨eq,same⟩ | ⟨lt,diff⟩⟩ := compareBits_spec q (candidate q t).1.key
  · simp only [find,eq,ite_true,Option.some.injEq]
    constructor
    · intro ident
      have he : (candidate q t).1 = ⟨q,id⟩ := by
        rw [← ident]
        exact congrArg (fun k ↦ Entry.mk k (candidate q t).1.id) same.symm
      rw [← he]
      exact candidate_mem h q
    intro mem
    exact congrArg Entry.id (candidate_hit h mem)
  · simp only [find,ite_eq_right lt.ne,reduceCtorEq,false_iff]
    intro mem
    have he : (candidate q t).1 = ⟨q,id⟩ := candidate_hit h mem
    exact diff.apart (congrArg (fun e ↦ bit e.key (compareBits q (candidate q t).1.key).1) he.symm)

theorem find_cost (h : Good 0 t) (q : Bits) : (find q t).2 ≤ 2 * span q + 3 := by
  have one := candidate_cost (q := q) h (Nat.zero_le _)
  have two := (compareBits_spec q (candidate q t).1.key).1
  dsimp only [find]
  omega

end Tree

end BeeKEMVariants.Dynamic.Directory
