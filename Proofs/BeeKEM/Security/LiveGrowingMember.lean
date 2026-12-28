module

public import Proofs.BeeKEM.Security.LiveGrowingStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing

open Wave

variable {U : Type} {P : Suite} [DecidableEq U] {N : Network U P} {s v : View}

def Later (N : Network U P) (v s : View) : Prop :=
  ∀ e ∈ s, e ∉ v → v ⊆ N.dag.past e ∧ N.isUpdate e = true

namespace Later

variable (h : Later N v s)
include h

omit [DecidableEq U] in
theorem after : After N v s := by
  intro e he out
  obtain ⟨le, yes⟩ := h e he out
  refine ⟨le, ?_⟩
  cases eq : N.msg e <;> simp_all only [Network.isUpdate, Message.added, Bool.false_eq_true]

theorem member {x : U} (sub : v ⊆ s) (active : (N.materialize v).Member x) :
    (N.materialize s).Member x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases more : (s \ v).Nonempty
    · have pos : s.Nonempty := more.mono Finset.sdiff_subset
      have small := N.dag.prior_lt pos
      have early (e : Nat) (he : e ∈ v) := h.after.split (e := e) more he
      have prev := ih _ small (fun _ he ↦ h _ (small.1 he))
        (fun {_} he ↦ Finset.mem_filter.mpr ⟨sub he, early _ he⟩)
      have later (e : Nat) (he : e ∈ N.dag.batch s) :
          ∃ u m ds, N.msg e = .update u m ds := by
        obtain ⟨hs, le⟩ := Finset.mem_filter.mp he
        have upd := (h e hs (fun hv ↦ le.not_gt (early e hv))).2
        cases eq : N.msg e with
        | update => exact ⟨_, _, _, rfl⟩
        | _ => simp [Network.isUpdate, eq] at upd
      rw [Network.materialize, dite_eq_left pos]
      dsimp only
      split
      · have hit : N.dag.cut s ∈ s := (Finset.mem_filter.mp (N.dag.cut_mem pos)).1
        obtain ⟨u, m, ds, eq⟩ := later _ (Finset.mem_filter.mpr ⟨s.max'_mem pos, Finset.le_max' _ _ hit⟩)
        rw [eq, Message.apply, Tree.Member, Tree.key_install]
        split
        · exact ⟨_, rfl⟩
        · exact prev
      · refine (Batch.membership _ _ _).mpr ⟨.inl prev, ?_⟩
        rintro ⟨msg, hm, rm⟩
        obtain ⟨e, he, rfl⟩ := N.mem_payload.mp hm
        obtain ⟨_, _, _, eq⟩ := later _ he
        rw [eq] at rm
        contradiction
    · have eq : s = v := Finset.Subset.antisymm (fun {i} hi ↦ by_contra
        fun ne ↦ more ⟨i, Finset.mem_sdiff.mpr ⟨hi, ne⟩⟩) sub
      rw [eq]
      exact active

end Later

structure Fixed (v : View) (users : List U) (g : Public.Group U P) : Prop where
  base : v ⊆ g.seen
  later : Later g.net v g.seen
  memberAt : ∀ x ∈ users, (g.net.materialize v).Member x
  size : occupied (g.net.materialize v) = users.length
  received : ∀ x ∈ users, v ⊆ g.inbox x

namespace Fixed

variable {g : Public.Group U P} {users : List U} (h : Fixed v users g)
include h

theorem active {x : U} (hx : x ∈ users) (lo : v ⊆ s) (hi : s ⊆ g.seen) :
    (g.net.materialize s).Member x :=
  Later.member (fun _ he ↦ h.later _ (hi he)) lo (h.memberAt x hx)

theorem member {x : U} (hx : x ∈ users) : (g.tree x).Member x :=
  h.active hx (h.received x hx) (g.sub x)

theorem height {x : U} (hx : x ∈ users) :
    (g.tree x).depth = Nat.clog 2 (users.length+1) := by
  have post : Later g.net v (g.inbox x) := fun _ he ↦ h.later _ (g.sub x he)
  rw [Public.Group.tree, post.after.depth (h.received _ hx), h.size]

theorem post (I : Public.Inputs U P) {u : U} (hu : u ∈ users) :
    Fixed v users (Round.post I g u) := by
  let m := Round.message I g u
  have stable := (g.unchanged u m).restrict h.base
  have same : (Round.post I g u).net.materialize v = g.net.materialize v := stable.materialize
  refine ⟨h.base.trans (Finset.subset_insert _ _), ?_, by rw [same]; exact h.memberAt,
    by rw [same]; exact h.size, ?_⟩
  · intro e he out
    rcases Finset.mem_insert.mp he with rfl | he
    · have now : (Round.post I g u).net.msg g.rank = m := ite_eq_left rfl
      have past : (Round.post I g u).net.dag.past g.rank = g.inbox u := parents_new _ _ _
      rw [past, Network.isUpdate, now]
      exact ⟨h.received u hu, rfl⟩
    · have old := g.unchanged u m
      change v ⊆ (g.network u m).dag.past e ∧ (g.network u m).isUpdate e = true
      rw [old.past _ he, Network.isUpdate, old.msg _ he]
      exact h.later e he out
  · intro x hx
    change v ⊆ g.advance u x
    rw [Public.Group.advance]
    split
    · exact (h.received x hx).trans (Finset.subset_insert _ _)
    · exact h.received _ hx

theorem spread {e : Nat} (seen : e ∈ g.seen) (ys : List U) :
    Fixed v users (Growing.spread g e seen ys) := by
  constructor
  · rw [Growing.spread.seen]
    exact h.base
  · rw [Growing.spread.net, Growing.spread.seen]
    exact h.later
  · rw [Growing.spread.net]
    exact h.memberAt
  · rw [Growing.spread.net]
    exact h.size
  · intro x hx
    rw [Growing.spread.inbox]
    split
    · exact (h.received x hx).trans Finset.subset_union_left
    · exact h.received x hx

theorem ready {x : U} (hx : x ∈ users) {e : Nat} (seen : e ∈ g.seen)
    (past : g.net.dag.past e = v) (fresh : e ∉ g.inbox x) : g.ready x e = true := by
  have mem := h.active hx ((h.received x hx).trans Finset.subset_union_left)
    (Finset.union_subset (g.sub x) (g.net.dag.event_subset g.closed seen))
  rw [Public.Group.ready, Public.Group.merge, ite_eq_left rfl, past, decide_eq_true fresh,
    decide_eq_true (h.received x hx), Option.isSome_iff_exists.mpr mem]
  rfl

end Fixed

end Proofs.BeeKEM.Security.Live.Growing
