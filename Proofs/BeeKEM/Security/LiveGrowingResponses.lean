module

public import Proofs.BeeKEM.Security.LiveGrowingWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing

open IdealSecret Live.Wave

variable {U Ω : Type} {P : Suite} {n : Nat} [DecidableEq U] {a b : U} {xs : List U}
    {g : Public.Group U P} (I : Public.Inputs U P) (k : Nat)
    (out : Public.Root U P → Bits n) (t : Nat → Bits n) (w : Nat → Bool)

theorem responses_split (s : Public.State U P) (j : Nat) (rs rw : List (Request U)) :
    responses I k out t w s j (rs ++ rw) =
      responses I k out t w s j rs ++
        responses I k out t w (feed I k s rs) (j + challengeCount (record I k s rs)) rw := by
  induction rs generalizing s j with
  | nil => rfl
  | cons r rs ih =>
    let d := I.plain k s r
    let tr : Transcript U := ⟨Public.graph s, record I k d.state rs, false, false⟩
    have cost : challengeCount (record I k s (r :: rs)) =
        r.cost + challengeCount (record I k d.state rs) := tr.count r d
    rw [cost, ← Nat.add_assoc]
    exact congrArg (List.cons _) (ih d.state (j+r.cost))

theorem Prepared.waiting (h : Prepared a b xs g) :
    Round.Waiting g.seen (g.net.materialize g.seen) g ∅ (a :: b :: xs) := by
  refine ⟨h.distinct, h.sync, ?_, fun x hx ↦ (h.members x).mpr hx,
    fun _ _ _ ↦ Finset.notMem_empty _⟩
  intro x hx
  rw [Public.Group.tree, h.sync x hx]

def returned (j : Nat) (u : U) (e : Nat) (tree : Tree U P) : Bits n :=
  if w j then out ⟨u,e,tree⟩ else t j

def middle (a b : U) (xs : List U) (g : Public.Group U P) : List (Response U P n) :=
  let tree := g.net.materialize g.seen
  [.inl (.published (xs.length+5) (Round.entry I g a)),
   .inr (some (returned out t w 0 a (xs.length+4) tree)),
   .inl (.published 1 (Round.entry I (Round.post I g a) b)),
   .inr (some (returned out t w 1 b (xs.length+5) tree))]

theorem pair_responses (h : Prepared a b xs g) :
    responses I k out t w (some g, ∅) 0 (pair a b (xs.length+4)) =
      middle I out t w a b xs g := by
  have first := h.waiting
  have next := first.next I
  have nb : b ≠ a := fun eq ↦ (List.nodup_cons.mp h.distinct).1 (by simp [eq])
  have cnt : (Round.post I g a).count b = 0 :=
    (other_count nb (Round.message I g a)).trans (h.others b nb)
  have rank : (Round.post I g a).rank = xs.length+5 := (nextId_insert _).trans
    (congrArg Nat.succ h.rank)
  have left : xs.length+4+1 = g.count a + 1 := congrArg Nat.succ (h.count.trans h.rank).symm
  have right : 1 = (Round.post I g a).count b + 1 := congrArg Nat.succ cnt.symm
  have eq : pair a b (xs.length+4) =
      request a (g.count a+1) ++ request b ((Round.post I g a).count b+1) :=
    congrArg₂ (· ++ ·) (congrArg (request a) left) (congrArg (request b) right)
  rw [eq]
  simp only [request, List.cons_append, List.nil_append, responses, first.publish I k,
    first.challenge I k, next.publish I k, next.challenge I k]
  simp only [middle, Public.responseAt, Sum.map_inl, Sum.map_inr, Option.map_some, id_eq,
    Round.address, first.prior a List.mem_cons_self, next.prior b List.mem_cons_self,
    rank, cnt, h.count, h.rank]
  rfl

omit [DecidableEq U] in
theorem setup_count (good : (a :: b :: xs).Nodup) :
    challengeCount (setupLog a b xs) = 0 := by
  apply List.countP_eq_zero.mpr
  intro q mem
  have ok := early good q mem
  cases q <;> first | contradiction | exact Bool.false_ne_true

def lastTwo (a b : U) (d : Public.Group U P) : List (Response U P n) :=
  [.inl (.snapshot (I.snapshot (some d) k a)), .inl (.snapshot (I.snapshot (some d) k b))]

theorem observed (r : Nat) (good : (a :: b :: xs).Nodup) :
    ∃ g d rest, Prepared a b xs g ∧ Joined a b xs g.seen (xs.length+4) d ∧
      responses I k out t w (none, ∅) 0 (requests a b xs r) =
        responses I k out t w (none, ∅) 0 (setup a b xs) ++
        middle I out t w a b xs g ++ rest ++ lastTwo I k a b (finish I a b d r) := by
  obtain ⟨g, initial, ready⟩ := prepare I k good
  obtain ⟨p, send, pending⟩ := fork I k ready
  obtain ⟨d, deliver, sync⟩ := join I k pending
  let us := used a b (xs.length+4)
  let start := setup a b xs ++ pair a b (xs.length+4)
  let tail := exchange a b xs (xs.length+4) ++ steps a r ++ steps b r
  have left : a ∈ a :: b :: xs := List.mem_cons_self
  have right : b ∈ a :: b :: xs := List.mem_cons_of_mem _ List.mem_cons_self
  have first := rotate.run I k us sync.toFixed left r
  have second := rotate.run I k us (rotate.fixed I sync.toFixed left r) right r
  have before : feed I k (none, ∅) (start ++ tail) = (some (finish I a b d r), us) :=
    ((initial.append send).append ((deliver.append first).append second)).state
  have split : requests a b xs r = (start ++ tail) ++ close a b := by
    simp only [requests, firstPhase, start, tail, List.append_assoc]
  obtain ⟨j, line⟩ := responses_append I k out t w (none, ∅) 0 (start ++ tail) (close a b)
  obtain ⟨l, other⟩ := responses_append I k out t w (none, ∅) 0 start tail
  have pairEq : responses I k out t w (none, ∅) 0 start =
      responses I k out t w (none, ∅) 0 (setup a b xs) ++ middle I out t w a b xs g := by
    unfold start
    rw [responses_split, initial.state, initial.log, setup_count good]
    exact congrArg (_ ++ ·) (pair_responses I k out t w ready)
  refine ⟨g, d, responses I k out t w (feed I k (none, ∅) start) l tail, ready, sync, ?_⟩
  rw [split, line, before, other, pairEq]
  rfl

variable (D : Data U Ω P n) (x : Ω) (r : Nat)

def Received (a b : U) (xs : List U) (rs : List (Response U P n)) : Prop :=
  ∃ start rest g sa sb,
    Prepared a b xs g ∧
    (g.net.materialize g.seen).depth = Nat.clog 2 (xs.length+3) ∧
    rs = .inl (.ready (D.initial x)) :: (start ++
      middle (D.publicInputs x) out t w a b xs g ++ rest ++
      [.inl (.snapshot sa), .inl (.snapshot sb)]) ∧
    (0 < k → k ≤ r → sa.held = latestPairs D x a (xs.length+6+r) k ∧
      sb.held = latestPairs D x b (xs.length+6+r+r) k)

variable (good : (a :: b :: xs).Nodup)
include good

theorem received_responses :
    Received k out t w D x r a b xs
      (.inl (.ready (D.initial x)) ::
        responses (D.publicInputs x) k out t w (none, ∅) 0 (requests a b xs r)) := by
  let I := D.publicInputs x
  obtain ⟨g, d, rest, start, sync, hist⟩ := observed I k out t w r good
  let z := finish I a b d r
  have height := start.toLeader.height
  rw [start.toLeader.leader_view] at height
  refine ⟨responses I k out t w (none, ∅) 0 (setup a b xs), rest, g,
    I.snapshot (some z) k a, I.snapshot (some z) k b, start, height,
    congrArg (List.cons _) hist, fun pos le ↦ finish.held D x sync pos le⟩

theorem original_responses :
    ∃ rs, Received k (D.rootOutput x) t w D x r a b xs rs ∧
      ∀ guess, (D.controller.source.game.run (player a b xs r guess) k w (x,t)).guess =
        guess rs := by
  obtain ⟨_, _, _, run⟩ := run (D.publicInputs x) k r good
  exact ⟨_, received_responses k (D.rootOutput x) t w D x r good,
    fun guess ↦ congrArg Transcript.guess (run.original t w D x guess)⟩

theorem derived_responses (f : Transform Ω n) :
    ∃ rs, Received k (output D f x) t w D x r a b xs rs ∧
      ∀ guess, ((D.derived f).game.run (player a b xs r guess) k w (x,t)).guess =
        guess rs := by
  obtain ⟨_, _, _, run⟩ := run (D.publicInputs x) k r good
  exact ⟨_, received_responses k (output D f x) t w D x r good,
    fun guess ↦ congrArg Transcript.guess (run.derived t w D f x guess)⟩

end Proofs.BeeKEM.Security.Live.Growing
