module

public import Proofs.BeeKEM.Security.LiveIntervalReplies

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {Ω : Type} {n k p r : Nat} [DecidableEq U] {a b : U} {xs : List U}
    {watch : Watch} {D : Data U Ω P n} {x : Ω} {out : Public.Root U P → Bits n}
    {t : Nat → Bits n} {w : Nat → Bool} {rs : List (Response U P n)}

def Received (k : Nat) (out : Public.Root U P → Bits n) (t : Nat → Bits n) (w : Nat → Bool)
    (D : Data U Ω P n) (x : Ω) (a b : U) (xs : List U) (p r : Nat) (watch : Watch)
    (rs : List (Response U P n)) : Prop :=
  let I := D.publicInputs x
  let e := target p xs.length
  ∃ g d between rest,
    Prepared a b xs p g ∧ Joined a b xs g.seen e d ∧
    (g.net.materialize g.seen).depth = Nat.clog 2 (xs.length+3) ∧
    rs = .inl (.ready (D.initial x)) ::
      (earlyReplies I k a (observe p watch) (p+1) ++ between ++ middle I out t w a b e g ++
        rest ++ lastTwo I k a b (finish I a b d r))

namespace Received

variable (h : Received k out t w D x a b xs p r watch rs)

include h

theorem early {j : Nat} (pos : 0 < j) (le : j ≤ p+1) (take : observe p watch j = true) :
    ∃ s, Sum.inl (.snapshot s) ∈ rs ∧ s.seen = earlyView j ∧ s.count = j+1 ∧
      (∃ tree, s.publicTree = some tree ∧ tree.depth = 1) ∧ s.held = earlyPairs D x a j k := by
  let I := D.publicInputs x
  let g := solo I a j
  let s := I.snapshot (some g) k a
  have lead := solo_leader I a j
  obtain ⟨_, _, _, _, _, _, _, eq⟩ := h
  have present : Sum.inl (.snapshot s) ∈ earlyReplies (n := n) I k a (observe p watch) (p+1) :=
    early_present I k a _ pos le take
  have ne : g.net.issued (g.inbox a) a ≠ ∅ := rotate.issued_ne I _ _ pos
  obtain ⟨seen, held⟩ := early_held D x a j k pos
  refine ⟨s, ?_, seen, lead.count.trans (solo_rank I a j), ⟨g.tree a, ?_, ?_⟩, held⟩
  · rw [eq]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ present))))
  · exact ite_eq_right ne
  · exact lead.height.trans (show Nat.clog 2 2 = 1 by decide)

theorem before :
    ∃ s, Sum.inl (.snapshot s) ∈ rs ∧ s.seen = earlyView (p+1) ∧
      s.held = earlyPairs D x a (p+1) k := by
  obtain ⟨s, present, seen, _, _, held⟩ :=
    h.early (Nat.succ_pos p) le_rfl (by simp [observe])
  exact ⟨s, present, seen, held⟩

theorem late :
    let e := target p xs.length
    ∃ start sa sb, rs = start ++ [.inl (.snapshot sa), .inl (.snapshot sb)] ∧
      e ∈ sa.seen ∧ e+1 ∈ sa.seen ∧ e ∈ sb.seen ∧ e+1 ∈ sb.seen ∧
      (0 < k → k ≤ r → sa.held = latestPairs D x a (e+2+r) k ∧
        sb.held = latestPairs D x b (e+2+r+r) k) := by
  let I := D.publicInputs x
  intro e
  obtain ⟨g, d, between, rest, _, sync, _, eq⟩ := h
  let z := finish I a b d r
  let start := Sum.inl (.ready (D.initial x)) ::
    (earlyReplies I k a (observe p watch) (p+1) ++ between ++ middle I out t w a b e g ++ rest)
  have aw : d.seen ⊆ z.inbox a := by
    rw [show z.inbox a = _ from (sync.aWindow I r).view]
    exact Finset.subset_union_left
  have bw : d.seen ⊆ z.inbox b := by
    rw [show z.inbox b = _ from (sync.bWindow I r).view]
    exact Finset.subset_union_left
  exact ⟨start, I.snapshot (some z) k a, I.snapshot (some z) k b, eq, aw sync.firstMem,
    aw sync.secondMem, bw sync.firstMem, bw sync.secondMem, sync.held D x⟩

end Received

variable (k : Nat) (out : Public.Root U P → Bits n) (t : Nat → Bits n) (w : Nat → Bool)
    (D : Data U Ω P n) (x : Ω) (p r : Nat) (watch : Watch) (good : (a :: b :: xs).Nodup)

include good

theorem received_responses :
    Received k out t w D x a b xs p r watch (.inl (.ready (D.initial x)) ::
      responses (D.publicInputs x) k out t w (none, ∅) 0 (requests a b xs p r watch)) := by
  let I := D.publicInputs x
  obtain ⟨g, d, rest, start, sync, hist⟩ := observed I k out t w p r watch good
  have height := start.toLeader.height
  rw [start.toLeader.leader_view] at height
  obtain ⟨tail, split⟩ := setup_split a b xs p watch
  rw [split, responses_split, early_responses] at hist
  exact ⟨g, d, _, rest, start, sync, height, congrArg (List.cons _) hist⟩

theorem original_responses :
    ∃ rs, Received k (D.rootOutput x) t w D x a b xs p r watch rs ∧
      ∀ guess, (D.controller.source.game.run (player a b xs p r watch guess) k w (x,t)).guess =
        guess rs := by
  obtain ⟨_, _, _, trace⟩ := run (D.publicInputs x) k p r watch good
  exact ⟨_, received_responses k (D.rootOutput x) t w D x p r watch good,
    fun guess ↦ congrArg Transcript.guess (trace.original t w D x guess)⟩

theorem derived_responses (f : Transform Ω n) :
    ∃ rs, Received k (output D f x) t w D x a b xs p r watch rs ∧
      ∀ guess, ((D.derived f).game.run (player a b xs p r watch guess) k w (x,t)).guess =
        guess rs := by
  obtain ⟨_, _, _, trace⟩ := run (D.publicInputs x) k p r watch good
  exact ⟨_, received_responses k (output D f x) t w D x p r watch good,
    fun guess ↦ congrArg Transcript.guess (trace.derived t w D f x guess)⟩

open Recovery.Choice (lead swap)

theorem dynamic_responses {l h : Nat} (pick : Pick U P n l h) (f : Transform Ω n) :
    let s := pick (D.initial x)
    ∃ rs, Received k (output D f x) t w D x (lead a b s.side) (lead b a s.side)
      xs s.p s.r s.watch rs ∧
      ((D.derived f).game.run (dynamic a b xs pick) k w (x,t)).guess = s.judge rs := by
  intro s
  obtain ⟨rs, seen, eq⟩ := derived_responses k t w D x s.p s.r s.watch (swap good s.side) f
  exact ⟨rs, seen, eq s.judge⟩

theorem dynamic_original_responses {l h : Nat} (pick : Pick U P n l h) :
    let s := pick (D.initial x)
    ∃ rs, Received k (D.rootOutput x) t w D x (lead a b s.side) (lead b a s.side)
      xs s.p s.r s.watch rs ∧
      (D.controller.source.game.run (dynamic a b xs pick) k w (x,t)).guess = s.judge rs := by
  intro s
  obtain ⟨rs, seen, eq⟩ := original_responses k t w D x s.p s.r s.watch (swap good s.side)
  exact ⟨rs, seen, eq s.judge⟩

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery
