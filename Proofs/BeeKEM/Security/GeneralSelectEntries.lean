module

public import Proofs.BeeKEM.Security.GeneralSelectTiming

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret SingleChallenge

variable {P : Suite} {Ω : Type} {m n q e : Nat} {v : BeeKEM.Sample (User m) P}
  {g : DAG} {qs : List (Query (User m))} {x : User m} {s s' : View}

theorem Entered.mono (h : Entered qs s x) (sub : s ⊆ s') : Entered qs s' x :=
  h.imp_right fun ⟨j, mem, event⟩ ↦ ⟨j, sub mem, event⟩

theorem entered_of_rotate (bound : Origin.Bounded q v)
    (adds : RecordsAdds v.net v.seen qs) (create : Query.create v.net.creator 0 ∈ qs)
    (mem : e ∈ v.seen) (rot : (v.net.msg e).Rotates x) : Entered qs (v.net.dag.past e) x := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    have member : (v.net.materialize (v.net.dag.past e)).Member x := by
      have ok := (v.honest e mem).1
      rw [← Archive.author mem rot]
      cases act : v.ops e <;> rw [act] at ok
      · exact ok.1
      · exact ok.1
      · exact ok
    rcases entered_or_refreshed bound adds create mem member with known | ⟨j, hj, _, up, _⟩
    · exact known
    · exact (ih j (v.net.dag.ranked hj) (v.closed e mem hj) up).mono
        (v.net.dag.past_closed e _ hj)

namespace Timing

structure EntryLog (g : DAG) (qs : List (Query (User m))) : Prop extends Actual g qs where
  entered : ∀ e, 0 < e → ∀ x, Query.update x e ∈ qs → Entered qs (g.past e) x
  ordered : ∀ x e l, 0 < e → 0 < l → Query.update x e ∈ qs → Query.update x l ∈ qs →
    e ∈ g.atEvent l ∨ l ∈ g.atEvent e

theorem EntryLog.later (log : EntryLog g qs) (leak : Query.compromise x s ∈ qs)
    (pos : 0 < e) (rev : Query.update x e ∈ qs) (fresh : e ∉ s) :
    ∀ l ∈ s, Query.update x l ∈ qs → l < e := by
  intro l seen up
  have early := (log.ordered x e l pos (log.positive x s leak l seen) rev up).resolve_left
    (fun old ↦ fresh (g.event_subset (log.closed x s leak) seen old))
  exact g.ranked ((Finset.mem_insert.mp early).resolve_left fun eq ↦ fresh (eq ▸ seen))

variable (D : Data (User m) Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  (A : Game.Player (User m) (Controller.Reply n (Reply (User m) P)))

theorem entries :
    let t := D.controller.source.game.run A k w ω
    EntryLog t.dag t.log := by
  have record := Archive.recorded D k ω w A
  let y := D.controller.final A k w ω
  have bound : Origin.Bounded (y.seen.sup id) y :=
    fun i hi ↦ ⟨(D.numbered.present _ _ hi).1, Nat.le_succ_of_le (Finset.le_sup (f := id) hi)⟩
  refine ⟨actual D k ω w A, ?_, ?_⟩
  · intro i pos b up
    obtain ⟨hi, rot⟩ := (record.updates b i up).resolve_left pos.ne'
    rw [← D.controller.final_graph]
    exact entered_of_rotate bound (D.publishes.recorded A k w ω).1
      (D.creator_recorded k ω w A ⟨i, hi⟩) hi rot
  · intro b i j pi pj ri rj
    have hi := ((record.updates b i ri).resolve_left pi.ne').1
    have hj := ((record.updates b j rj).resolve_left pj.ne').1
    rw [← D.controller.final_graph]
    exact Archive.ordered D k ω w A b i j (operationLog.update.mpr ⟨ri, hi⟩)
      (operationLog.update.mpr ⟨rj, hj⟩)

theorem entries_derived (f : Transform Ω n) :
    let t := (D.derived f).game.run A k w ω
    EntryLog t.dag t.log := by
  rw [Data.adapt_run]
  exact entries D k ω w _

end Timing
end Proofs.BeeKEM.Security.Live.Wide.Select
