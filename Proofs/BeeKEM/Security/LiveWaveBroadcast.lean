module

public import Proofs.BeeKEM.Security.LiveWaveInvite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wave

variable {U : Type} {P : Suite} [DecidableEq U] {g : Public.Group U P}
    {a x : U} {xs : List U} {i : Nat}

def feed (I : Public.Inputs U P) (k : Nat) (s : Public.State U P) (qs : List (Request U)) :=
  qs.foldl (fun st r ↦ (I.plain k st r).state) s

def sendTo (a : U) (ctr : Nat) (ys : List U) : List (Request U) :=
  ys.map (Request.deliver a ctr)

namespace Pending

variable (h : Pending a xs x i g)
include h

theorem invited : g.invited x i = true := by
  obtain ⟨p, eq⟩ := h.invite
  rw [Public.Group.invited, eq]
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true rfl, decide_eq_true ?_⟩
  intro j hj member
  rw [h.absentBefore j hj] at member
  contradiction

theorem merged (u : U) : g.merge u i u = g.seen := by
  rw [Public.Group.merge, ite_eq_left rfl, h.last, Finset.union_eq_right.mpr (g.sub u)]

theorem ready {u : U} (mem : u ∈ x :: xs) (new : i ∉ g.inbox u) :
    g.ready u i = true := by
  have post := Option.isSome_iff_exists.mpr ((h.members u).mpr (List.mem_cons_of_mem _ mem))
  rw [Public.Group.ready, h.merged, post, decide_eq_true new]
  rw [Bool.and_eq_true]
  refine ⟨rfl, ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · rw [Bool.or_eq_true]
    exact .inr h.invited
  · rw [Bool.or_eq_true]
    exact .inl (decide_eq_true (h.previous u (List.mem_cons_of_mem _ mem)))

theorem received (u : U) :
    let d := g.receive u i h.pos
    Pending a xs x i d ∧ d.inbox u = d.seen ∧
      ∀ z, g.inbox z = g.seen → d.inbox z = d.seen := by
  have stayed (z : U) : g.inbox z ⊆ g.merge u i z := by
    unfold Public.Group.merge
    split
    · exact Finset.subset_union_left
    · exact Finset.Subset.refl _
  have keep (z : U) (complete : g.inbox z = g.seen) : g.merge u i z = g.seen :=
    Finset.Subset.antisymm ((g.receive u i h.pos).sub z) (complete ▸ stayed z)
  refine ⟨⟨?_, h.pos, h.last, h.hit, h.invite, h.absentBefore,
    fun z hz ↦ (h.previous z hz).trans (stayed z), keep a h.sent⟩, h.merged u, keep⟩
  exact ⟨h.count, h.size, h.members, h.absent⟩

theorem deliver {u : U} (mem : u ∈ x :: xs) :
    ∃ d, (g.deliver a (xs.length + 2) u).state = some d ∧ Pending a xs x i d ∧
      d.inbox u = d.seen ∧ ∀ z, g.inbox z = g.seen → d.inbox z = d.seen := by
  rw [Public.Group.deliver, h.hit]
  dsimp only
  rw [dite_eq_left h.pos]
  by_cases old : i ∈ g.inbox u
  · have complete : g.inbox u = g.seen := Finset.Subset.antisymm (g.sub u)
      (h.last ▸ g.net.dag.event_subset (g.localClosed u) old)
    have denied : g.ready u i ≠ true := by simp [Public.Group.ready, old]
    rw [ite_eq_right denied]
    exact ⟨g, rfl, h, complete, fun _ h ↦ h⟩
  · rw [ite_eq_left (h.ready mem old)]
    exact ⟨_, rfl, h.received u⟩

theorem send (I : Public.Inputs U P) (k : Nat) (used : Finset (U × Nat)) (ys : List U)
    (ok : ∀ u ∈ ys, u ∈ x :: xs) :
    ∃ d, feed I k (some g, used) (sendTo a (xs.length + 2) ys) = (some d, used) ∧
      Pending a xs x i d ∧ ∀ u, u ∈ ys ∨ g.inbox u = g.seen → d.inbox u = d.seen := by
  induction ys generalizing g with
  | nil =>
    exact ⟨g, rfl, h, fun _ hu ↦ hu.resolve_left (List.not_mem_nil)⟩
  | cons u ys ih =>
    obtain ⟨b, eq, pending, here, keep⟩ := h.deliver (ok u List.mem_cons_self)
    have step : (I.plain k (some g, used) (.deliver a (xs.length + 2) u)).state =
        (some b, used) := congrArg (fun state ↦ (state, used)) eq
    obtain ⟨d, next, ready, complete⟩ := ih pending (fun _ hv ↦ ok _ (List.mem_cons_of_mem _ hv))
    refine ⟨d, ?_, ready, ?_⟩
    · change feed I k (I.plain k (some g, used) _).state (sendTo _ _ ys) = _
      rw [step, next]
    · intro z hz
      apply complete
      rcases hz with hz | sync
      · rcases List.mem_cons.mp hz with rfl | hv
        · exact .inr here
        · exact .inl hv
      · exact .inr (keep _ sync)

theorem broadcast (I : Public.Inputs U P) (k : Nat) (used : Finset (U × Nat)) :
    ∃ d, feed I k (some g, used) (sendTo a (xs.length + 2) (x :: xs)) = (some d, used) ∧
      Joined a (x :: xs) d := by
  obtain ⟨d, eq, pending, sync⟩ := h.send I k used (x :: xs) (fun _ hv ↦ hv)
  refine ⟨d, eq, pending.toRoster, fun z hz ↦ ?_⟩
  rcases List.mem_cons.mp hz with rfl | hz
  · exact pending.sent
  · exact sync _ (.inl hz)

end Pending

def invitations (a : U) : List U → List (Request U)
  | [] => []
  | x :: xs => invitations a xs ++ .add a x :: sendTo a (xs.length + 2) (x :: xs)

def setup (a : U) (xs : List U) : List (Request U) := .create a [] :: invitations a xs

theorem feed_append (I : Public.Inputs U P) (k : Nat) (s : Public.State U P)
    (qs rs : List (Request U)) : feed I k s (qs ++ rs) = feed I k (feed I k s qs) rs :=
  List.foldl_append

theorem build (I : Public.Inputs U P) (k : Nat) (good : (a :: xs).Nodup) :
    ∃ d, feed I k (none, ∅) (setup a xs) = (some d, ∅) ∧ Joined a xs d := by
  induction xs with
  | nil => exact ⟨_, rfl, Joined.create _ _⟩
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp good
    obtain ⟨new, distinct⟩ := List.nodup_cons.mp rest
    have notIn : a ∉ xs := fun ha ↦ fresh (List.mem_cons_of_mem _ ha)
    have out : x ∉ a :: xs := by
      intro hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact fresh List.mem_cons_self
      · exact new hx
    obtain ⟨g, old, joined⟩ := ih (List.nodup_cons.mpr ⟨notIn, distinct⟩)
    let b := g.publish a (.add x (I.initial x))
    have step : (I.plain k (some g, ∅) (.add a x)).state = (some b, ∅) := by
      simp only [Public.Inputs.plain, Public.Inputs.process, joined.allowed out, ↓reduceIte]
      rfl
    obtain ⟨d, post, all⟩ := (joined.pending (I.initial x) out).broadcast I k ∅
    refine ⟨d, ?_, all⟩
    rw [setup, invitations, ← List.cons_append, feed_append]
    rw [← setup, old]
    change feed I k (I.plain k (some g, ∅) (.add a x)).state _ = _
    rw [step]
    exact post

end Proofs.BeeKEM.Security.Live.Wave
