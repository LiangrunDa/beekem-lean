module

public import Proofs.BeeKEM.Security.LiveRejoinReplies

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {Ω : Type} {n k p l r : Nat} [DecidableEq U] {a b : U} {xs : List U}
    {watch : Watch} {D : Data U Ω P n} {x : Ω} {out : Public.Root U P → Bits n}
    {t : Nat → Bits n} {w : Nat → Bool} {rs : List (Response U P n)}

variable {v : View} {g : Public.Group U P} {e : Nat}

theorem Joined.held (D : Data U Ω P n) (x : Ω) (h : Joined a b xs v e g) (positive : 0 < k)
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

def Received (k : Nat) (out : Public.Root U P → Bits n) (t : Nat → Bits n) (w : Nat → Bool)
    (D : Data U Ω P n) (x : Ω) (a b : U) (xs : List U) (p l r : Nat) (watch : Watch)
    (rs : List (Response U P n)) : Prop :=
  let I := D.publicInputs x
  let e := index p xs.length l
  ∃ g d between rest,
    Prepared a b xs p g ∧ Joined a b [] (loop I a b g l).seen e d ∧
    ((loop I a b g l).net.materialize (loop I a b g l).seen).depth = Nat.clog 2 (xs.length+3+l) ∧
    rs = .inl (.ready (D.initial x)) ::
      (earlyReplies I k a (observe p watch) (p+1) ++ between ++ reports I a b g l ++
        middle I out t w a b e (loop I a b g l) ++
        rest ++ lastTwo I k a b (finish I a b d r))

namespace Received

variable (h : Received k out t w D x a b xs p l r watch rs)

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
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ present)))))
  · exact ite_eq_right ne
  · exact lead.height.trans (show Nat.clog 2 2 = 1 by decide)

theorem before :
    ∃ s, Sum.inl (.snapshot s) ∈ rs ∧ s.seen = earlyView (p+1) ∧
      s.held = earlyPairs D x a (p+1) k := by
  obtain ⟨s, present, seen, _, _, held⟩ :=
    h.early (Nat.succ_pos p) le_rfl (by simp [observe])
  exact ⟨s, present, seen, held⟩

theorem late :
    let e := index p xs.length l
    ∃ start sa sb, rs = start ++ [.inl (.snapshot sa), .inl (.snapshot sb)] ∧
      e ∈ sa.seen ∧ e+1 ∈ sa.seen ∧ e ∈ sb.seen ∧ e+1 ∈ sb.seen ∧
      (0 < k → k ≤ r → sa.held = latestPairs D x a (e+2+r) k ∧
        sb.held = latestPairs D x b (e+2+r+r) k) := by
  let I := D.publicInputs x
  intro e
  obtain ⟨g, d, between, rest, _, sync, _, eq⟩ := h
  let z := finish I a b d r
  let start := Sum.inl (.ready (D.initial x)) ::
    (earlyReplies I k a (observe p watch) (p+1) ++ between ++ reports I a b g l ++
        middle I out t w a b e (loop I a b g l) ++ rest)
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
    (D : Data U Ω P n) (x : Ω) (p l r : Nat) (watch : Watch) (good : (a :: b :: xs).Nodup)

include good

theorem received_responses :
    Received k out t w D x a b xs p l r watch (.inl (.ready (D.initial x)) ::
      responses (D.publicInputs x) k out t w (none, ∅) 0 (requests a b xs p l r watch)) := by
  let I := D.publicInputs x
  obtain ⟨g, d, rest, start, sync, hist⟩ := observed I k out t w p l r watch good
  have height : ((loop I a b g l).net.materialize (loop I a b g l).seen).depth =
      Nat.clog 2 (xs.length+3+l) := by
    have occ := loop.size I (prepared start) l
    dsimp only at occ
    rw [(materialize_fits _ _).height, occ, start.size, List.length_cons]
    congr 1
    omega
  obtain ⟨tail, split⟩ := setup_split a b xs p watch
  rw [split, responses_split, early_responses] at hist
  exact ⟨g, d, _, rest, start, sync, height, congrArg (List.cons _) hist⟩

theorem original_responses :
    ∃ rs, Received k (D.rootOutput x) t w D x a b xs p l r watch rs ∧
      ∀ guess, (D.controller.source.game.run (player a b xs p l r watch guess) k w (x,t)).guess =
        guess rs := by
  obtain ⟨_, _, _, trace⟩ := run (D.publicInputs x) k p l r watch good
  exact ⟨_, received_responses k (D.rootOutput x) t w D x p l r watch good,
    fun guess ↦ congrArg Transcript.guess (trace.original t w D x guess)⟩

theorem derived_responses (f : Transform Ω n) :
    ∃ rs, Received k (output D f x) t w D x a b xs p l r watch rs ∧
      ∀ guess, ((D.derived f).game.run (player a b xs p l r watch guess) k w (x,t)).guess =
        guess rs := by
  obtain ⟨_, _, _, trace⟩ := run (D.publicInputs x) k p l r watch good
  exact ⟨_, received_responses k (output D f x) t w D x p l r watch good,
    fun guess ↦ congrArg Transcript.guess (trace.derived t w D f x guess)⟩

open Recovery.Choice (lead swap)

theorem dynamic_responses {u d h : Nat} (pick : Choose U P n u d h) (f : Transform Ω n) :
    let s := pick (D.initial x)
    ∃ rs, Received k (output D f x) t w D x (lead a b s.side) (lead b a s.side)
      xs s.p s.loops s.r s.watch rs ∧
      ((D.derived f).game.run (dynamic a b xs pick) k w (x,t)).guess = s.judge rs := by
  intro s
  obtain ⟨rs, seen, eq⟩ := derived_responses k t w D x s.p s.loops s.r s.watch (swap good s.side) f
  exact ⟨rs, seen, eq s.judge⟩

theorem dynamic_original_responses {u d h : Nat} (pick : Choose U P n u d h) :
    let s := pick (D.initial x)
    ∃ rs, Received k (D.rootOutput x) t w D x (lead a b s.side) (lead b a s.side)
      xs s.p s.loops s.r s.watch rs ∧
      (D.controller.source.game.run (dynamic a b xs pick) k w (x,t)).guess = s.judge rs := by
  intro s
  obtain ⟨rs, seen, eq⟩ := original_responses k t w D x s.p s.loops s.r s.watch (swap good s.side)
  exact ⟨rs, seen, eq s.judge⟩

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin
