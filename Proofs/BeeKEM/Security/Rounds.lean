module

public import Proofs.BeeKEM.Security.Symbolic
public import Proofs.BeeKEM.Security.Parallel
public import Proofs.BeeKEM.Security.Structural
public import Proofs.BeeKEM.Security.Provenance

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {P : Suite} {U : Type} [DecidableEq U] {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {s all : View} {i c κ ctr : Nat} {qs : List (Query U)}
  {a u : U} {τ : Tape P}

def Joint (N : Network U P) (s : View) : Prop :=
  ∀ i ∈ N.dag.batch s, N.dag.past i = N.dag.prior s ∧
    ∃ u m ds, N.msg i = .update u m ds

theorem checked_step (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hi : i ∈ N.dag.batch s) (joint : Joint N s) (sub : s ⊆ all)
    (keep : ∀ x p, Internal (broadcasts N (N.dag.batch s)) p →
      p ∉ (N.materialize (N.dag.prior s)).direct x)
    {t : Tree U P} (chk : Checked N all t)
    (ov : Overlay (Internal (broadcasts N (N.dag.batch s))) (N.materialize (N.dag.prior s)) t) :
    let next := Batch.applyOne t (N.msg i)
    Checked N all next ∧
      Overlay (Internal (broadcasts N (N.dag.batch s))) (N.materialize (N.dag.prior s)) next := by
  have his := sub (N.dag.batch_sub s hi)
  obtain ⟨hp, u, m, ds, he⟩ := joint _ hi
  obtain ⟨enabled, send⟩ := honest i his
  have dummy := fresh.spare his
  rw [hp] at enabled send dummy
  cases ha : ops i with
  | update x τ =>
    rw [ha] at enabled send
    let b := N.materialize (N.dag.prior s)
    have pf : b.Perfect := (materialize_fits _ _).perfect
    have pers : Registered N all (τ.key 0) := by
      apply registered_fresh (x := x) his
      simp [send, Action.send, Message.fresh]
    have layers (v) (hv : v ∈ (b.plan K x τ).path.layers) :
        v ∈ broadcasts N all ∧ Internal (broadcasts N (N.dag.batch s)) v.pk := by
      have eq : v ∈ (N.msg i).versions := by rw [send]; exact hv
      exact ⟨mem_broadcasts.mpr ⟨i, his, eq⟩,
        ⟨v, mem_broadcasts.mpr ⟨i, hi, eq⟩, rfl⟩⟩
    have step := ov.extend chk.origins pf enabled pers layers (dummy _ _ ha)
      (ds := b.direct x) (fun _ h ↦ h) (keep x)
    dsimp only
    rw [send]
    refine ⟨⟨unique_splice chk.unique _ _ _, step.1, ?_⟩, step.2⟩
    have len : (b.plan K x τ).path.layers.length = t.depth :=
      (Tree.plan_length pf x).trans ov.depth.symm
    exact chk.roots.splice (ov.perfect pf) len (by
      have hg := fresh.subgroup his
      rw [send] at hg
      exact hg) _ _
  | _ => simp [ha, Action.send, he] at send

theorem checked_joint (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (hf : N.dag.Fork s)
    (prev : Checked N all (N.materialize (N.dag.prior s))) (joint : Joint N s) :
    Checked N all (N.materialize s) := by
  have keep (x : U) (p : P.PK) (h : Internal (broadcasts N (N.dag.batch s)) p) :
      p ∉ (N.materialize (N.dag.prior s)).direct x := by
    obtain ⟨v, hv, rfl⟩ := h
    obtain ⟨j, hj, hm⟩ := mem_broadcasts.mp hv
    have out : j ∉ N.dag.prior s := fun hin ↦ N.dag.not_past j (N.dag.before_batch hin hj)
    exact fresh_not_retired fresh ((N.dag.prior_lt hf.1).1.trans sub)
      (sub (N.dag.batch_sub s hj)) out hm x
  let b := N.materialize (N.dag.prior s)
  let recent := Internal (broadcasts N (N.dag.batch s))
  have pass (ids : List Nat) (subids : ∀ j ∈ ids, j ∈ N.dag.batch s)
      (t : Tree U P) (chk : Checked N all t) (ov : Overlay recent b t) :
      Checked N all (Batch.pass t (ids.map N.msg)) := by
    induction ids generalizing t with
    | nil => exact chk
    | cons j ids ih =>
      obtain ⟨chk', ov'⟩ := checked_step honest fresh (subids j (by simp)) joint sub keep chk ov
      exact ih (fun l hl ↦ subids l (List.mem_cons_of_mem j hl)) _ chk' ov'
  rw [Network.at_fork hf]
  have last := pass (N.dag.batch s).sort (fun _ h ↦ (Finset.mem_sort _).mp h) b prev (.same _)
  exact last.of_pass

inductive Rounds (N : Network U P) : View → Prop where
  | empty : Rounds N ∅
  | event (i : Nat) : Rounds N (N.dag.past i) → Rounds N (N.dag.atEvent i)
  | updates {s : View} : N.dag.Fork s → Joint N s → Rounds N (N.dag.prior s) → Rounds N s
  | membership {s : View} : N.dag.Fork s →
      (∀ i ∈ N.dag.batch s, ∀ x m ds, N.msg i ≠ .update x m ds) →
      Rounds N (N.dag.prior s) → Rounds N s

theorem Rounds.checked (rounds : Rounds N s) (sub : s ⊆ all)
    (honest : N.Honest K ops all) (fresh : Fresh N ops all) :
    Checked N all (N.materialize s) := by
  induction rounds with
  | empty => exact checked_start _ _
  | event i _ ih =>
    exact checked_next honest fresh (sub (Finset.mem_insert_self i _))
      (ih ((Finset.subset_insert _ _).trans sub))
  | updates fork joint _ ih =>
    exact checked_joint honest fresh sub fork (ih ((N.dag.prior_lt fork.1).1.trans sub)) joint
  | membership fork structural _ ih =>
    exact checked_structural sub fork (ih ((N.dag.prior_lt fork.1).1.trans sub)) structural

theorem BeePred.symbolic_rounds (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hc : Query.challenge a ctr c ∈ qs) (hi : c ∈ all) (up : ops c = .update u τ)
    (rounds : Rounds N (N.dag.past c)) :
    ¬ Knows (broadcasts N all) (Disclosed N qs κ all c)
      (τ.key (N.materialize (N.dag.past c)).depth) :=
  safe.symbolic snap closed honest fresh hc hi up (checked_next honest fresh hi
    (rounds.checked (closed c hi) honest fresh))

end Proofs.BeeKEM.Security
