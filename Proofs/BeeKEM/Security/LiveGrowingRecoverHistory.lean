module

public import Proofs.BeeKEM.Security.LiveGrowingRecoverTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery

open Live.Wave

variable {U Ω : Type} {P : Suite} {n : Nat} [DecidableEq U]
    {a b : U} {xs : List U} {g d z : Public.Group U P}

structure Trail (g d : Public.Group U P) : Prop where
  seen : g.seen ⊆ d.seen
  old : Unchanged g.net d.net g.seen

namespace Trail

omit [DecidableEq U] in
theorem refl (g : Public.Group U P) : Trail g g :=
  ⟨Finset.Subset.refl _, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

omit [DecidableEq U] in
theorem trans (h : Trail g d) (h' : Trail d z) : Trail g z :=
  ⟨h.seen.trans h'.seen, h'.old.creator.trans h.old.creator, h'.old.initial.trans h.old.initial,
    fun i hi ↦ (h'.old.past i (h.seen hi)).trans (h.old.past i hi),
    fun i hi ↦ (h'.old.msg i (h.seen hi)).trans (h.old.msg i hi)⟩

theorem publish (u : U) (msg : Message U P) : Trail g (g.publish u msg) :=
  ⟨Finset.subset_insert _ _, g.unchanged u msg⟩

theorem deliver (u : U) (c : Nat) (x : U) :
    ∃ d, (g.deliver u c x).state = some d ∧ Trail g d := by
  unfold Public.Group.deliver
  split
  · exact ⟨g, rfl, refl _⟩
  · split_ifs
    · exact ⟨_, rfl, Finset.Subset.refl _, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · exact ⟨g, rfl, refl _⟩
    · exact ⟨g, rfl, refl _⟩

variable (I : Public.Inputs U P) (k : Nat) (g : Public.Group U P) (used : Finset (U × Nat))

theorem step (r : Request U) :
    ∃ d, (I.plain k (some g, used) r).state.1 = some d ∧ Trail g d := by
  cases r with
  | create u others => cases others <;> exact ⟨g, rfl, refl _⟩
  | add | remove | update =>
    simp only [Public.Inputs.plain, Public.Inputs.process]
    split
    · exact ⟨_, rfl, publish _ _⟩
    · exact ⟨g, rfl, refl _⟩
  | deliver => exact deliver _ _ _
  | _ => exact ⟨g, rfl, refl _⟩

theorem feed_all (rs : List (Request U)) :
    ∃ d, (feed I k (some g, used) rs).1 = some d ∧ Trail g d := by
  induction rs generalizing g used with
  | nil => exact ⟨g, rfl, refl _⟩
  | cons r rs ih =>
    obtain ⟨d, eq, first⟩ := step I k g used r
    let p := (I.plain k (some g, used) r).state
    obtain ⟨z, final, last⟩ := ih d p.2
    refine ⟨z, ?_, first.trans last⟩
    change (feed I k (p.1, p.2) rs).1 = some z
    rw [show p.1 = _ from eq, final]

theorem of_feed {used' : Finset (U × Nat)} {rs : List (Request U)}
    (eq : feed I k (some g, used) rs = (some d, used')) : Trail g d := by
  obtain ⟨b, endState, old⟩ := feed_all I k g used rs
  rw [eq] at endState
  exact (Option.some.inj endState).symm ▸ old

end Trail

variable (D : Data U Ω P n) (x : Ω) (k r : Nat)

structure Timeline (a b : U) (xs : List U) (g d : Public.Group U P) : Prop where
  prepared : Prepared a b xs g
  recovered : Repaired D x a b g
  synced : Joined a b xs g.seen (xs.length+4) d
  trail : Trail g (Growing.finish (D.publicInputs x) a b d r)

theorem timeline (good : (a :: b :: xs).Nodup) :
    let I := D.publicInputs x
    ∃ g d, Timeline D x r a b xs g d ∧
      let z := Growing.finish I a b d r
      Run I k (none, ∅) (requests a b xs r) (some z, used a b (xs.length+4))
        (log a b xs r (z.inbox a) (z.inbox b)) := by
  intro I
  obtain ⟨g, beginning, ready, basic⟩ := prepared D x k good
  obtain ⟨p, send, pending⟩ := fork I k ready
  obtain ⟨d, deliver, sync⟩ := join I k pending
  have run := endgame I k r sync ((beginning.append send).append deliver)
  let z := Growing.finish I a b d r
  have old : Trail g d := Trail.of_feed I k g ∅ (send.append deliver).state
  have more : Trail d z := ⟨finish.seen I a b d r, finish.old I a b d r⟩
  exact ⟨g, d, ⟨ready, basic, sync, old.trans more⟩, splice I k r run⟩

namespace Timeline

variable {D x r} (h : Timeline D x r a b xs g d)

local notation "endGroup" => Growing.finish (D.publicInputs x) a b d r

include h

theorem before : 1 ∈ (endGroup).net.dag.past 3 := by
  rw [h.trail.old.past _ h.prepared.three]
  exact h.recovered.before

theorem healing :
    ∃ p, (endGroup).net.materialize ((endGroup).net.dag.past 3) = two a b p (D.initial x b) := by
  rw [h.trail.old.past _ h.prepared.three,
    (h.trail.old.restrict (g.closed _ h.prepared.three)).materialize]
  exact h.recovered.shape

theorem prior {c : Nat} (which : c = xs.length + 4 ∨ c = xs.length + 5) :
    (endGroup).net.dag.past c = g.seen := by
  have keep := finish.old (D.publicInputs x) a b d r
  rcases which with rfl | rfl
  · exact (keep.past _ h.synced.firstMem).trans h.synced.left
  · exact (keep.past _ h.synced.secondMem).trans h.synced.right

theorem shared {c : Nat} (which : c = xs.length + 4 ∨ c = xs.length + 5) :
    Levels (Source D x a) ((endGroup).net.materialize ((endGroup).net.dag.past c)) := by
  rw [h.prior which, h.trail.old.materialize]
  exact h.recovered.levels

end Timeline

end Proofs.BeeKEM.Security.Live.Growing.Recovery
