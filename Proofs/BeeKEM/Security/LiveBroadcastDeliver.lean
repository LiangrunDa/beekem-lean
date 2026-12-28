module

public import Proofs.BeeKEM.Security.LiveBroadcastStage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast

open Live.Wave

variable {U : Type} {P : Suite}

variable [DecidableEq U] {a b : U} {c : U → Nat} {xs us : List U}
    {v : View} {e i j : Nat} {g : Public.Group U P} {rows : List (U × Nat)}

def relay (us : List U) (c : U → Nat) (rows : List (U × Nat)) : List (Request U) :=
  rows.flatMap fun (u,_) ↦ sendTo u (c u) (us.erase u)

def relayLog (us : List U) (c : U → Nat) (rows : List (U × Nat)) : List (Query U) :=
  rows.flatMap fun (u,_) ↦ deliveries u (c u) (us.erase u)

theorem Pending.independent (p : Pending v c a i g) (q : Pending v c b j g) (ne : i ≠ j)
    (ys : List U) : Pending v c a i (spread g j q.mem ys) := by
  have same (x : U) : i ∈ (spread g j q.mem ys).inbox x ↔ i ∈ g.inbox x := by
    rw [spread.inbox]
    split
    · simp [DAG.atEvent, q.prior, p.fresh, ne]
    · rfl
  refine ⟨?_, p.fresh, ?_, (spread.index q.mem ys a (c a)).trans p.index,
    (same a).mpr p.mine, fun x h hit ↦ p.absent x h ((same x).mp hit)⟩
  · rw [spread.seen]; exact p.mem
  · rw [spread.net]; exact p.prior

structure Delivered (us : List U) (rows : List (U × Nat)) (g d : Public.Group U P) : Prop where
  net : d.net = g.net
  seen : d.seen = g.seen
  old : ∀ x, g.inbox x ⊆ d.inbox x
  got : ∀ x ∈ us, ∀ u i, (u,i) ∈ rows → i ∈ d.inbox x

variable (I : Public.Inputs U P) (k : Nat)

theorem relay_run (used : Finset (U × Nat)) (good : us.Nodup) (active : Rejoin.Active v us g)
    (unique : (rows.map Prod.snd).Nodup)
    (pending : ∀ u i, (u,i) ∈ rows → Pending v c u i g) :
    ∃ d, Run I k (some g, used) (relay us c rows) (some d, used) (relayLog us c rows) ∧
      Delivered us rows g d ∧ Rejoin.Active v us d := by
  induction rows generalizing g with
  | nil =>
    exact ⟨g, Run.nil _ _ _, ⟨rfl, rfl, fun _ ↦ Finset.Subset.refl _,
      fun _ _ _ _ hit ↦ (List.not_mem_nil hit).elim⟩, active⟩
  | cons row rows ih =>
    obtain ⟨u, i⟩ := row
    have p := pending u i List.mem_cons_self
    have ready (x : U) (mem : x ∈ us.erase u) : g.ready x i = true := by
      obtain ⟨ne, inside⟩ := good.mem_erase_iff.mp mem
      exact active.ready inside p.mem p.prior (p.absent _ ne)
    let ys := us.erase u
    let d := spread g i p.mem ys
    have first := spread.run I k used p.mem p.index (good.erase _) ready
    rw [List.map_cons, List.nodup_cons] at unique
    have rest (x : U) (j : Nat) (hit : (x,j) ∈ rows) : Pending v c x j d := by
      have ne : j ≠ i := fun eq ↦ unique.1 (List.mem_map.mpr ⟨(x,j), hit, eq⟩)
      exact (pending x j (List.mem_cons_of_mem _ hit)).independent p ne ys
    obtain ⟨z, after, delivered, active'⟩ := ih (active.spread p.mem ys) unique.2 rest
    have sub (x : U) : g.inbox x ⊆ d.inbox x := by
      rw [show d.inbox x = _ from spread.inbox p.mem ys x]
      split
      · exact Finset.subset_union_left
      · exact Finset.Subset.refl _
    refine ⟨z, first.append after, ⟨delivered.net.trans (spread.net _ _),
      delivered.seen.trans (spread.seen _ _), fun x ↦ (sub _).trans (delivered.old x), ?_⟩, active'⟩
    intro x mem y j hit
    rcases List.mem_cons.mp hit with eq | later
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      apply delivered.old
      by_cases own : x = y
      · subst x; exact sub _ p.mine
      have inside : x ∈ ys := good.mem_erase_iff.mpr ⟨own, mem⟩
      rw [show d.inbox x = _ from spread.inbox p.mem ys x, ite_eq_left inside]
      exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · exact delivered.got _ mem y j later

structure Joined (v : View) (us : List U) (e : Nat) (g : Public.Group U P) : Prop where
  active : Rejoin.Active v us g
  synced : ∀ x ∈ us, g.inbox x = g.seen
  rank : g.rank = e + us.length
  sent : ∀ u i, (u,i) ∈ us.zipIdx e → i ∈ g.seen ∧ i ∉ v ∧ g.net.dag.past i = v

theorem Staged.join (h : Staged v us c e us g) (good : us.Nodup) :
    ∃ d, Run I k (some g, spent c us) (relay us c (us.zipIdx e)) (some d, spent c us)
      (relayLog us c (us.zipIdx e)) ∧ Joined v us e d := by
  have unique : ((us.zipIdx e).map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  obtain ⟨d, trace, delivered, active⟩ :=
    relay_run I k (spent c us) good h.active unique h.pending
  refine ⟨d, trace, active, ?_, (congrArg nextId delivered.seen).trans h.rank, ?_⟩
  · intro x hx
    apply Finset.Subset.antisymm (d.sub _)
    rw [delivered.seen]
    intro i mem
    by_cases old : i ∈ v
    · exact active.received _ hx old
    obtain ⟨u, sent⟩ := h.covered _ mem old
    exact delivered.got _ hx u i sent
  · intro u i sent
    have p := h.pending u i sent
    rw [delivered.net, delivered.seen]
    exact ⟨p.mem, p.fresh, p.prior⟩

def counter (a : U) (e : Nat) (u : U) := if u = a then e+1 else 1

theorem before {p : Nat} (h : Prepared a b xs p g) :
    let us := a :: b :: xs
    let e := target p xs.length
    let c := counter a e
    ∃ d, Run I k (some g, ∅) (send c us ++ relay us c (us.zipIdx e))
      (some d, spent c us) (records c e us ++ relayLog us c (us.zipIdx e)) ∧
      Joined g.seen us e d := by
  intro members num c
  have ready : ∀ x ∈ members, g.count x + 1 = c x ∧ g.inbox x = g.seen := by
    intro x hx
    refine ⟨?_, h.sync x hx⟩
    by_cases eq : x = a
    · subst x; simp [c, counter, h.count, h.rank, num]
    · simp [c, counter, eq, h.others x eq]
  have active : Rejoin.Active g.seen members g :=
    ⟨h.fixed.base, h.fixed.later, h.fixed.memberAt, h.fixed.received⟩
  obtain ⟨j, sent, staged⟩ := stage I k active h.rank rfl ready h.distinct (List.Subset.refl _)
  obtain ⟨d, after, done⟩ := staged.join I k h.distinct
  exact ⟨d, sent.append after, done⟩

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast
