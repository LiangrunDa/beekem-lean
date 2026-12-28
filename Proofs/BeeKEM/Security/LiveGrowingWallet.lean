module

public import Proofs.BeeKEM.Security.LiveGrowingScope
public import Proofs.BeeKEM.Security.GeneralSeriesWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing

open Live.Wave

variable {U Ω : Type} {P : Suite} {n r k : Nat} [DecidableEq U]
    (I : Public.Inputs U P) (g : Public.Group U P) (u : U)

namespace rotate

theorem newest :
    let p := Round.post I g u
    p.net.issued (p.inbox u) u = insert (g.rank+1) (g.net.issued (g.inbox u) u) := by
  let p := Round.post I g u
  have mem : (p.net.personal u (g.rank+1)).isSome = true := by
    have msg : p.net.msg g.rank = Round.message I g u := ite_eq_left rfl
    simp [Network.personal, msg, Round.message, Message.fresh]
  have before : p.net.issued (g.inbox u) u = g.net.issued (g.inbox u) u :=
    ((g.unchanged u (Round.message I g u)).restrict (g.sub u)).issued _
  have box : p.inbox u = insert g.rank (g.inbox u) := ite_eq_left rfl
  change p.net.issued (p.inbox u) u = _
  rw [box, ← before, Network.issued, Network.issued, Finset.image_insert,
    Finset.insert_comm, Finset.filter_insert, ite_eq_left mem]

theorem higher (j : Nat) (hj : j ∈ g.net.issued (g.inbox u) u) : j < g.rank+1 := by
  rcases Finset.mem_insert.mp (Finset.mem_filter.mp hj).1 with rfl | hj
  · exact Nat.succ_pos _
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  exact Nat.succ_lt_succ (lt_nextId (g.sub u hi))

theorem prepend (k : Nat) :
    let p := Round.post I g u
    p.net.archive (p.inbox u) u (.last (k+1)) =
      (I.patch u g.rank (g.tree u)).personal :: g.net.archive (g.inbox u) u (.last k) := by
  let p := Round.post I g u
  have msg : p.net.msg g.rank = Round.message I g u := ite_eq_left rfl
  have key : p.net.personal u (g.rank+1) = some (I.patch u g.rank (g.tree u)).personal := by
    simp [Network.personal, msg, Round.message, Message.fresh]
  have old : p.net.archive (g.inbox u) u (.last k) = g.net.archive (g.inbox u) u (.last k) :=
    ((g.unchanged u (Round.message I g u)).restrict (g.sub u)).archive _ _
  have before : p.net.issued (g.inbox u) u = g.net.issued (g.inbox u) u :=
    ((g.unchanged u (Round.message I g u)).restrict (g.sub u)).issued _
  have fresh : g.rank+1 ∉ g.net.issued (g.inbox u) u :=
    fun hj ↦ lt_irrefl _ (higher g u _ hj)
  change p.net.archive (p.inbox u) u (.last (k+1)) = _
  rw [← old, Network.archive, Network.archive, newest I g u, before, Retention.keep,
    Retention.keep, Finset.sort_insert _ (fun j hj ↦ (higher g u j hj).le) fresh,
    List.take_succ_cons, List.filterMap_cons, key]

theorem issued_ne (positive : 0 < r) :
    let p := rotate I g u r
    p.net.issued (p.inbox u) u ≠ ∅ := by
  cases r with
  | zero => contradiction
  | succ r =>
    simp only [rotate, newest]
    exact (Finset.insert_nonempty _ _).ne_empty

end rotate

variable (D : Data U Ω P n) (x : Ω)

def latestKeys (u : U) (next k : Nat) : List P.PK :=
  List.ofFn fun i : Fin k ↦ (D.tape x u (next - (i.val+1))).key 0

omit [DecidableEq U] in
theorem latestKeys.cons (next k : Nat) :
    latestKeys D x u (next+1) (k+1) =
      (D.tape x u next).key 0 :: latestKeys D x u next k := by
  rw [latestKeys, latestKeys, List.ofFn_succ]
  simp

theorem rotate.keys (enough : k ≤ r) :
    let p := rotate (D.publicInputs x) g u r
    p.net.archive (p.inbox u) u (.last k) = latestKeys D x u (g.rank+r) k := by
  induction k generalizing r with
  | zero => simp [Network.archive, Retention.keep, latestKeys]
  | succ k ih =>
    cases r with
    | zero => contradiction
    | succ r =>
      simp only [rotate, prepend, ih (Nat.le_of_succ_le_succ enough), rank, Nat.add_succ,
        latestKeys.cons]
      simp only [Data.publicInputs, Tree.plan_personal]

def latestPairs (u : U) (next k : Nat) : List (P.PK × P.SK) :=
  (latestKeys D x u next k).map fun p ↦ (p, (D.keys x).sk p)

omit [DecidableEq U] in
theorem latestPairs.length (next k : Nat) : (latestPairs D x u next k).length = k := by
  simp [latestPairs, latestKeys]

variable {a b : U} {g} {xs : List U} {v : View}

theorem finish.held (h : Joined a b xs v (xs.length+4) g) (positive : 0 < k)
    (enough : k ≤ r) :
    let I := D.publicInputs x
    let d := finish I a b g r
    (I.snapshot (some d) k a).held = latestPairs D x a (xs.length+6+r) k ∧
    (I.snapshot (some d) k b).held = latestPairs D x b (xs.length+6+r+r) k := by
  let I := D.publicInputs x
  let p := rotate I g a r
  let d := finish I a b g r
  have ne : a ≠ b := fun eq ↦ (List.nodup_cons.mp h.distinct).1 (by simp [eq])
  have box : d.inbox a = p.inbox a := rotate.other I p b r ne
  have old : Unchanged p.net d.net (p.inbox a) := (rotate.old I p b r).restrict (p.sub _)
  have validA : d.net.issued (d.inbox a) a ≠ ∅ := by
    rw [box, old.issued]
    exact rotate.issued_ne I g a (positive.trans_le enough)
  have validB : d.net.issued (d.inbox b) b ≠ ∅ :=
    rotate.issued_ne I p b (positive.trans_le enough)
  have rank : p.rank = xs.length+6+r :=
    (rotate.rank I g a r).trans (congrArg (· + r) h.next)
  change (I.snapshot (some d) k a).held = _ ∧ (I.snapshot (some d) k b).held = _
  simp only [Public.Inputs.snapshot, Public.Inputs.retained, ite_eq_right validA,
    ite_eq_right validB]
  have archiveB : d.net.archive (d.inbox b) b (.last k) = latestKeys D x b (p.rank+r) k :=
    rotate.keys p b D x enough
  rw [box, old.archive, rotate.keys g a D x enough, archiveB, rank, h.next]
  exact ⟨rfl, rfl⟩

end Proofs.BeeKEM.Security.Live.Growing
