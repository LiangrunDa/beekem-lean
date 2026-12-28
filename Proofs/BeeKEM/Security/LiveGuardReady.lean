module

public import Proofs.BeeKEM.Security.LiveGuardChoiceFinite
public import Proofs.BeeKEM.Security.GeneralSeriesInitial

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open SingleChallenge IdealSecret Series

variable {P : Suite} {n q : Nat} (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat)
    (x : Draw P q) {i : Slot q} {u : Bool} {tail : Fork.Tail P n}

def ReadyChoice (u : Bool) (i : Slot q) (r : Earlier i) (tail : Fork.Tail P n) : Prop :=
  ∀ y : Nat → Bits n, ∀ ctr,
    let D := (generate q K e).controller
    let tr := D.source.game.run (player tail) k (fun _ ↦ false) (x,y)
    let final := D.final (player tail) k (fun _ ↦ false) (x,y)
    Game.Accept k true tr → i.val+1 ∈ final.seen →
    final.ops (i.val+1) = .update u ((generate q K e).tape x u (i.val+1)) →
    Query.challenge u ctr (i.val+1) ∈ tr.log →
    r.val = 0 → 0 < k → Query.compromise (!u) {1} ∈ tr.log →
      UpdatedAt final.net (final.net.dag.past (i.val+1)) (!u)

theorem ready_later (r : Earlier i) (later : r.val ≠ 0 ∨ k = 0) :
    ReadyChoice K e k x u i r tail := by
  intro _ _ _ _ _ _ _ _ _ first positive
  exact (later.elim (fun h ↦ h first) (fun h ↦ positive.ne h.symm)).elim

variable {give : Bool → P.PK → Bool}

theorem given_of_ready (t : Nat → Bits n) (dummy z : Bits n)
    {a : Bits n → Transcript Bool} {p : Public.Root Bool P} (r : Earlier i)
    (ok : PolicyOpen tail) (queries : Game.QueryBound (player tail) (q+1))
    (ready : ReadyChoice K e k x u i r tail)
    (hit : ((generate q K e).controller.tree (player tail) k x).continuation i.val t = some a)
    (located : (generate q K e).targetRoot x k (player tail) i.val t = some p)
    (choice : choose x u i r p = true)
    (accepted : Game.Accept k true (a z))
    (available : ∀ b j, (b, j) ≠ (u, i.succ) → (b, j) ≠ (!u, early i r) →
      give b (key x b j) = true) :
    Public.Given (P := P) give (((generate q K e).publicInputs x).wallets
      k i.val t dummy z ((generate q K e).rootOutput x) (player tail)) := by
  let D := generate q K e
  let A := player tail
  have op := (D.target_spec x k A i.val t located).1
  obtain ⟨owner, other⟩ := choose_key choice
  obtain ⟨y, same, run, target⟩ := D.actual_target k i.val t dummy z A x hit located
  obtain ⟨present, up, tree, ctr, challenge⟩ := target
  rw [op] at present tree
  rw [op, owner] at up
  rw [op, owner, ← run] at challenge
  rw [← run] at accepted
  rw [tree] at other
  exact given_of_entries_initial K e k (x,y) (fun _ ↦ false) ok queries accepted.1 present
    up challenge r other (ready y ctr accepted present up challenge) same available

theorem partSingle_ready (u : Bool) (i : Slot q) (r : Earlier i) (b : Bool)
    (t : Position.Prefix (Bits n) (i.val+1)) (pad outside real : Bits n)
    (ok : PolicyOpen tail) (queries : Game.QueryBound (player tail) (q+1))
    (ready : ReadyChoice K e k x u i r tail)
    (value : ∀ p, Root x p → p.author = u → p.op - 1 = i.val →
      (generate q K e).rootOutput x p = real)
    (available : ∀ a j, (a, j) ≠ (u, i.succ) → (a, j) ≠ (!u, early i r) →
      give a (key x a j) = true) :
    ((x, t), outside) ∈ partSingle K e (player tail) k u i r b ↔
      ∃ tr, ((generate q K e).publicInputs x).guarded k i.val (Position.extend t pad) pad
        (if b then real else outside) (fun p _ ↦ (generate q K e).rootOutput x p)
        (choose x u i r) give (player tail) = some tr ∧ Game.Accept k true tr := by
  let D := generate q K e
  have many := (open_real_bounded D x k ok queries).roots_mono
    (fun _ valid ↦ peer_mem K e x valid)
  rw [D.guard_accept]
  refine (partSingle_iff K e (player tail) k u i r b x t pad outside real ?_).trans ?_
  · intro p hit chosen
    obtain ⟨pos, valid⟩ := Data.open_hit (D := D) many hit
    exact value p valid (choose_key chosen).1 pos
  · refine ⟨?_, fun ⟨yes, picked, _⟩ ↦ ⟨yes, picked⟩⟩
    rintro ⟨⟨a, hit, accepted⟩, p, loc, chosen⟩
    exact ⟨⟨a, hit, accepted⟩, ⟨p, loc, chosen⟩,
      given_of_ready K e k x _ _ _ r ok queries ready hit loc chosen accepted available⟩

end Proofs.BeeKEM.Security.Live.Repeated
