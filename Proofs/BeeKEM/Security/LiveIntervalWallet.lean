module

public import Proofs.BeeKEM.Security.LiveIntervalFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery

open Live.Wave

variable {U : Type} {P : Suite}

variable {Ω : Type} {n : Nat} [DecidableEq U] (D : Data U Ω P n) (x : Ω)
    (a : U) (j k : Nat)

def earlyKeys :=
  (latestKeys D x a (j+1) j ++ [D.initial x a]).take k

def earlyPairs :=
  (earlyKeys D x a j k).map fun p ↦ (p, (D.keys x).sk p)

omit [DecidableEq U] in
theorem earlyPairs.length : (earlyPairs D x a j k).length = min k (j+1) := by
  simp [earlyPairs, earlyKeys, latestKeys]

theorem early_archive :
    let I := D.publicInputs x
    let g := solo I a j
    g.net.archive (g.inbox a) a (.last k) = earlyKeys D x a j k := by
  let I := D.publicInputs x
  induction j generalizing k with
  | zero =>
    cases k <;> simp [earlyKeys, latestKeys, solo, rotate, Public.Group.create, Data.publicInputs,
      Network.archive, Retention.keep, Network.issued, Network.personal, Finset.filter_singleton]
  | succ j ih =>
    cases k with
    | zero => simp [Network.archive, Retention.keep, earlyKeys]
    | succ k =>
      let g := solo I a j
      change (Round.post I g a).net.archive ((Round.post I g a).inbox a) a (.last (k+1)) = _
      rw [rotate.prepend I g a k, earlyKeys, latestKeys.cons, List.cons_append, List.take_succ_cons]
      congr 1
      · rw [show g.rank = j+1 from solo_rank I a j]
        simp only [I, Data.publicInputs, Tree.plan_personal]
      · exact ih k

theorem early_held (pos : 0 < j) :
    let I := D.publicInputs x
    let s := I.snapshot (some (solo I a j)) k a
    s.seen = earlyView j ∧ s.held = earlyPairs D x a j k := by
  let I := D.publicInputs x
  have ne : (solo I a j).net.issued ((solo I a j).inbox a) a ≠ ∅ :=
    rotate.issued_ne I _ _ pos
  refine ⟨solo_box I a j, ?_⟩
  change (I.snapshot (some (solo I a j)) k a).held = _
  simp only [Public.Inputs.snapshot, Public.Inputs.retained, ite_eq_right ne]
  rw [early_archive D x a j k]
  rfl

variable {a b : U} {g : Public.Group U P} {xs : List U} {v : View} {k e r : Nat}

theorem Joined.held (h : Joined a b xs v e g) (positive : 0 < k)
    (enough : k ≤ r) :
    let I := D.publicInputs x
    let d := finish I a b g r
    (I.snapshot (some d) k a).held = latestPairs D x a (e+2+r) k ∧
    (I.snapshot (some d) k b).held = latestPairs D x b (e+2+r+r) k := by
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
  have rank : p.rank = e+2+r :=
    (rotate.rank I g a r).trans (congrArg (· + r) h.next)
  change (I.snapshot (some d) k a).held = _ ∧ (I.snapshot (some d) k b).held = _
  simp only [Public.Inputs.snapshot, Public.Inputs.retained, ite_eq_right validA,
    ite_eq_right validB]
  have archiveB : d.net.archive (d.inbox b) b (.last k) = latestKeys D x b (p.rank+r) k :=
    rotate.keys p b D x enough
  rw [box, old.archive, rotate.keys g a D x enough, archiveB, rank, h.next]
  exact ⟨rfl, rfl⟩

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery
