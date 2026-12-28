module

public import Proofs.BeeKEM.Security.LiveGuardReady
public import Proofs.BeeKEM.Security.GeneralSeriesCovered
public import Proofs.BeeKEM.Security.GuardReplay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open SingleChallenge IdealSecret Batch.Path

variable {P : Suite} {n q : Nat} {tail : Fork.Tail P n}

section PublicChoice

open Series

variable (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat)
    (u : Bool) (i : Slot q) (r : Earlier i) (b : Bool) (x : Draw P q)
    (t : Position.Prefix (Bits n) (i.val+1)) (pad outside real : Bits n)
    {give : Bool → P.PK → Bool}

theorem ready_covered (ok : PolicyOpen tail) (cover : CoveredQueries u tail) :
    ReadyChoice K e k x u i r tail := by
  intro y ctr D tr final _ present up hc _
  have prior := covered_ready (generate q K e) k (x,y) (fun _ ↦ false) ok cover present up hc
  exact (peerReady_iff (generate q K e) k (x,y) (fun _ ↦ false) ok).mp prior

theorem partSingle_covered (ok : PolicyOpen tail)
    (queries : Game.QueryBound (player tail) (q+1)) (cover : CoveredQueries u tail)
    (value : ∀ p, Root x p → p.author = u → p.op - 1 = i.val →
      (generate q K e).rootOutput x p = real)
    (available : ∀ a j, (a, j) ≠ (u, i.succ) → (a, j) ≠ (!u, early i r) →
      give a (key x a j) = true) :
    ((x, t), outside) ∈ partSingle K e (player tail) k u i r b ↔
      ∃ tr, ((generate q K e).publicInputs x).guarded k i.val (Position.extend t pad) pad
        (if b then real else outside) (fun p _ ↦ (generate q K e).rootOutput x p)
        (choose x u i r) give (player tail) = some tr ∧ Game.Accept k true tr :=
  partSingle_ready K e k x u i r b t pad outside real ok queries
    (ready_covered K e k u i r x ok cover) value available

end PublicChoice

namespace Guard

variable {K : Keys P} {u : Bool} {i : Slot q} {r : Earlier i} {x : Sample P i}
    (e : P.SK ↪ Bits n) (k : Nat)

theorem event_ready (fill : P.SK) (v : Valid K (world K u r x)) (side : Valid K x.1.2)
    (ok : Series.PolicyOpen tail) (queries : Game.QueryBound (Series.player tail) (q+1))
    (ready : ReadyChoice K e k (world K u r x) u i r tail)
    (b : Bool) (t : Position.Prefix (Bits n) (i.val+1)) (z : Bits n) :
    ((world K u r x, t), z) ∈ partSingle K e (Series.player tail) k u i r b ↔
      (attach x t, z) ∈ (replay e u r fill (Series.player tail) k).event (width i) b := by
  refine (partSingle_ready K e k (world K u r x) u i r b t (e fill) z (e x.1.1.2.2)
    ok queries ready (selected_key (x := adjusted u r x) v e) (available u r x side)).trans ?_
  have eq := guarded e k v side ok queries (Position.extend t (e fill)) (e fill)
    (if b then e x.1.1.2.2 else z)
  dsimp only at eq
  rw [eq, ← judge_iff]
  rfl

theorem event_covered (fill : P.SK) (v : Valid K (world K u r x)) (side : Valid K x.1.2)
    (ok : Series.PolicyOpen tail)
    (queries : Game.QueryBound (Series.player tail) (q+1)) (cover : Series.CoveredQueries u tail)
    (b : Bool) (t : Position.Prefix (Bits n) (i.val+1)) (z : Bits n) :
    ((world K u r x, t), z) ∈ partSingle K e (Series.player tail) k u i r b ↔
      (attach x t, z) ∈ (replay e u r fill (Series.player tail) k).event (width i) b :=
  event_ready e k fill v side ok queries (ready_covered K e k u i r _ ok cover) b t z

end Guard
end Proofs.BeeKEM.Security.Live.Repeated
