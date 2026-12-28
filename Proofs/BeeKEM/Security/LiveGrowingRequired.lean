module

public import Proofs.BeeKEM.Security.LiveGrowingMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice

open IdealSecret SingleChallenge Wide Wide.Select

variable {U Ω : Type} {P : Suite} {n m q k r : Nat}

section Replay

open Live.Wave

variable {a b : U} {xs : List U}

theorem first_invite (a b : U) (xs : List U) :
    Query.add a b 2 ∈ setupLog a b xs := by
  induction xs with
  | nil => simp [setupLog, beginLog, addedLog]
  | cons _ _ ih => exact List.mem_append_left _ ih

theorem initial_segment (a b : U) (xs : List U) (r : Nat) :
    ∃ rs, Growing.requests a b xs r = beginAt a b ++ rs := by
  have pre : ∃ rs, Growing.setup a b xs = beginAt a b ++ rs := by
    induction xs with
    | nil => exact ⟨[], (List.append_nil _).symm⟩
    | cons u xs ih =>
      obtain ⟨_, eq⟩ := ih
      rw [Growing.setup, eq, List.append_assoc]
      exact ⟨_, rfl⟩
  obtain ⟨_, eq⟩ := pre
  simp only [Growing.requests, firstPhase, eq, List.append_assoc]
  exact ⟨_, rfl⟩

variable [DecidableEq U] (I : Public.Inputs U P) (k : Nat)

theorem invited (ne : b ≠ a) :
    ∃ g, feed I k (none, ∅) (beginAt a b) = (some g, ∅) ∧ 3 ∈ g.seen ∧
      2 ∈ g.net.dag.past 3 := by
  let g := Public.Group.create a (I.initial a)
  have create : Run I k (none, ∅) [.create a []] (some g, ∅) [.create a 0] := ⟨rfl, rfl⟩
  have initial : Leader a [] g := Leader.create _ _
  obtain ⟨_, one, base, rfl⟩ := send I k initial (show g.rank = 1 from rfl)
  let p := posted g a (Round.message I g a) []
  have pair : p.rank = 2 := posted.rank g a _ []
  obtain ⟨_, inviteRun, joined, rfl⟩ := invite I k base pair (x := b) (by simp [ne])
  let add : Message U P := .add b (I.initial b)
  let d := posted p a add [b]
  have third : d.rank = 3 := (posted.rank p a add [b]).trans (congrArg Nat.succ pair)
  obtain ⟨_, last, _, rfl⟩ := send I k joined third
  let z := posted d a (Round.message I d a) [b]
  refine ⟨z, (((create.append one).append inviteRun).append last).state, ?_, ?_⟩
  · rw [show z.seen = _ from posted.seen d a _ [b], third]
    exact Finset.mem_insert_self _ _
  · rw [show z.net = _ from posted.net d a _ [b], ← third, joined.past]
    rw [show d.seen = _ from posted.seen p a add [b], pair]
    exact Finset.mem_insert_self _ _

variable (D : Data U Ω P n) (f : Transform Ω n)
    (w : Nat → Bool) (ω : Coins Ω (Bits n)) (good : (a :: b :: xs).Nodup)

include good in
theorem branch_invited (r : Nat) (guess : Round.Judge U P n) :
    let tr := (D.derived f).game.run (Recovery.player a b xs r guess) k w ω
    2 ∈ tr.dag.past 3 := by
  let J := D.publicInputs ω.1
  intro tr
  have ne : b ≠ a := fun eq ↦ (List.nodup_cons.mp good).1 (by simp [eq])
  obtain ⟨g, early, mem, inside⟩ := invited J k ne
  obtain ⟨rs, start⟩ := initial_segment a b xs r
  obtain ⟨_, d, _, run⟩ := Growing.run J k r good
  have final := run.state
  rw [start, feed_append, early] at final
  have old := Trail.of_feed J k g ∅ final
  have eq : tr.dag = (Growing.finish J a b d r).net.dag := congrArg Transcript.dag
    ((splice J k r run).derived ω.2 w D f ω.1 guess)
  rw [eq, old.old.past _ mem]
  exact inside

end Replay

variable {a b : User m} {xs : List (User m)} {tr : Transcript (User m)} {i : Wide.Slot q}

namespace History

variable (trace : History a b xs k r tr) (good : (a :: b :: xs).Nodup)
    (past : 2 ∈ tr.dag.past 3) (which : i.val+1 = xs.length+4 ∨ i.val+1 = xs.length+5)

include trace

theorem enrolled : Query.add a b 2 ∈ tr.log := by
  obtain ⟨_, _, eq⟩ := trace.shapes
  rw [eq]
  exact logs.mpr (.inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (first_invite a b xs)))))))

include good

theorem only_second : Query.update a (xs.length+5) ∉ tr.log := by
  intro bad
  obtain ⟨_, _, eq⟩ := trace.shapes
  rw [eq] at bad
  have old := (logs.mp bad).resolve_left (by simp)
  simp only [Growing.log, firstLog, List.mem_append] at old
  rcases old with ((((prev | pair) | sent) | left) | right) | leak
  · have := (initial_update prev).2
    omega
  · have ne : a ≠ b := fun eq ↦ (List.nodup_cons.mp good).1 (by simp [eq])
    simp [pairLog, receipt, ne] at pair
  · rcases List.mem_append.mp sent with h | h <;>
      obtain ⟨_, _, bad⟩ := List.mem_map.mp h <;> contradiction
  · obtain ⟨_, le, eq⟩ := turns_only _ _ _ left
    have := (Query.update.inj eq).2
    omega
  · obtain ⟨_, le, eq⟩ := turns_only _ _ _ right
    have := (Query.update.inj eq).2
    omega
  · simp at leak

theorem healing_last (second : i.val+1 = xs.length+5) :
    Archive.LastRotation tr.dag tr.log (i.val+1) a 3 := by
  obtain ⟨mem, earlier⟩ := trace.prior _ (.inr second)
  refine ⟨Finset.mem_insert_of_mem mem, ?_⟩
  intro op inView up
  rcases Finset.mem_insert.mp inView with rfl | old
  · rw [second] at up
    exact (trace.only_second good up).elim
  · have lim := earlier op old
    by_contra! late
    obtain ⟨_, _, eq⟩ := trace.shapes
    rw [eq] at up
    have := update_range up late.le (by omega)
    omega

include past

theorem needs_peer {j : Wide.Slot q} (up : Query.update a (j.val+1) ∈ tr.log)
    (healed : 3 = j.val+1 ∨ 3 ∈ tr.dag.past (j.val+1))
    (less : ∀ u ∈ tr.dag.past (j.val+1), u < xs.length+4) :
    RequiresInitial tr.dag tr.log j b := by
  have ne : b ≠ a := fun eq ↦ (List.nodup_cons.mp good).1 (by simp [eq])
  refine ⟨a, up, ne, .inr ⟨2, ?_, a, trace.enrolled⟩, ?_⟩
  · exact before_of_before_at past (Finset.mem_insert.mpr healed)
  · rintro ⟨u, mem, _, sent, _⟩
    exact ne (trace.early_sender good sent (less _ mem))

include which

theorem needed : NeedsInitial tr.dag tr.log i b := by
  obtain ⟨earlier, range⟩ := trace.prior _ which
  rcases which with left | right
  · refine ⟨i, .refl, trace.needs_peer good past ?_ (.inr earlier) range⟩
    rw [left]
    exact trace.first.2
  · let j : Wide.Slot q := ⟨2, by omega⟩
    have edge : RequiresRow tr.dag tr.log i j := by
      refine ⟨b, a, ?_, ?_, earlier, trace.updates.2, trace.healing_last good right⟩
      · rw [right]
        exact trace.second.2
      · intro eq
        exact (List.nodup_cons.mp good).1 (by simp [eq])
    refine ⟨j, .tail .refl edge, trace.needs_peer good past trace.updates.2 (.inl rfl) ?_⟩
    intro u mem
    exact range u (tr.dag.trans earlier mem)

theorem least_peer : (least tr.dag tr.log i).initial b = true :=
  least_initial.mpr (trace.needed good past which)

theorem mark_peer {M : Mask m q} (required : M.Required tr.dag tr.log)
    (active : M.row i = true) : M.initial b = true :=
  required.initial active (trace.needed good past which)

theorem separate {M N : Mask m q} {tr' : Transcript (User m)}
    (other : History b a xs k r tr') (two : 2 ≤ k)
    (required : M.Required tr.dag tr.log) (active : M.row i = true)
    (time : N.Timed tr'.dag tr'.log k (i.val+1)) :
    M ≠ N := by
  intro eq
  subst N
  exact Bool.false_ne_true ((other.missing_creator which time two).symm.trans
    (trace.mark_peer good past which required active))

end History

end Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice
