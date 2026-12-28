module

public import Proofs.BeeKEM.Security.LiveGuardChallenge
public import Proofs.BeeKEM.Security.GeneralSeriesSchedule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open SingleChallenge IdealSecret Series

variable {P : Suite} {n q : Nat} (K : Keys P) (encode : P.SK ↪ Bits n) (k : Nat)
    (x : Draw P q) (t : Nat → Bits n) (dummy z : Bits n)
    {tail : Fork.Tail P n} {i : Slot q} {u : Bool} {a : Bits n → Transcript Bool}
    {p : Public.Root Bool P} {give : Bool → P.PK → Bool}

theorem given_of_accept (ok : PolicyOpen tail)
    (queries : Game.QueryBound (player tail) (q+1)) (schedule : Scheduled u tail)
    (hit : ((generate q K encode).controller.tree (player tail) k x).continuation i.val t = some a)
    (located : (generate q K encode).targetRoot x k (player tail) i.val t = some p)
    (owner : p.author = u) (r : Earlier i)
    (other : p.tree.key (!u) = some (peers x u i r))
    (accepted : Game.Accept k true (a z))
    (available : ∀ b j, (b, j) ≠ (u, i.succ) → (b, j) ≠ (!u, early i r) →
      give b (key x b j) = true) :
    Public.Given (P := P) give (((generate q K encode).publicInputs x).wallets
      k i.val t dummy z ((generate q K encode).rootOutput x) (player tail)) := by
  let D := generate q K encode
  let A := player tail
  have op := (D.target_spec x k A i.val t located).1
  obtain ⟨y, same, run, target⟩ := D.actual_target k i.val t dummy z A x hit located
  let ω := (x, y)
  let w := fun _ : Nat ↦ false
  let final := D.controller.final A k w ω
  obtain ⟨present, up, tree, ctr, challenge⟩ := target
  rw [op] at present tree
  rw [op, owner] at up
  rw [op, owner, ← run] at challenge
  have safe : BeePred (D.controller.source.game.run A k w ω).dag k
      (D.controller.source.game.run A k w ω).log := by
    change BeePred (D.controller.source.game.run A k (fun _ ↦ false) (x,y)).dag k
      (D.controller.source.game.run A k (fun _ ↦ false) (x,y)).log
    rw [run]
    exact accepted.1
  have view : (final.net.materialize (final.net.dag.past (i.val+1))).key (!u) =
      some (peers x u i r) := by rw [tree] at other; exact other
  exact given_of_entries K encode k ω w ok queries safe present up challenge r view
    (scheduled_ready D k ω w ok schedule _) same available

theorem guard_accept_iff (ok : PolicyOpen tail)
    (queries : Game.QueryBound (player tail) (q+1)) (schedule : Scheduled u tail)
    (r : Earlier i) (pick : Public.Root Bool P → Bool)
    (chosen : ∀ p, Root x p → pick p = true →
      p.author = u ∧ p.tree.key (!u) = some (peers x u i r))
    (available : ∀ b j, (b, j) ≠ (u, i.succ) → (b, j) ≠ (!u, early i r) →
      give b (key x b j) = true) :
    let D := generate q K encode
    let A := player tail
    (∃ tr, (D.publicInputs x).guarded k i.val t dummy z (fun p _ ↦ D.rootOutput x p)
      pick give A = some tr ∧ Game.Accept k true tr) ↔
      Public.accept k z ((D.controller.tree A k x).continuation i.val t) ∧
      ∃ p, D.targetRoot x k A i.val t = some p ∧ pick p = true := by
  intro D A
  rw [D.guard_accept]
  refine ⟨fun ⟨a, hit, _⟩ ↦ ⟨a, hit⟩, ?_⟩
  rintro ⟨⟨a, hit, accept⟩, p, loc, aye⟩
  have many := (open_real_bounded D x k ok queries).roots_mono
    (fun _ valid ↦ peer_mem K encode x valid)
  have valid := (Data.open_hit (D := D) many loc).2
  obtain ⟨owner, other⟩ := chosen p valid aye
  exact ⟨⟨a, hit, accept⟩, ⟨p, loc, aye⟩,
    given_of_accept K encode k x t dummy z ok queries schedule hit loc owner r other accept available⟩

end Proofs.BeeKEM.Security.Live.Repeated
