module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStory

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Public (boundary)

variable {s : GroupAt m P} {g : Public.Group (User m) P} {qs : List (Query (User m))}
    {z : Roster.Event (User m)} {u : User m} {d k a : Nat}

variable {D : Driver P n m} {st : Public.State (User m) P}
    {cut : Nat} {bits : Nat → Bits n} {r : Request (User m)}
    {next : Cost.Exposed.AnswerTo (User m) P n → Plan P n m}

structure Pending (qs : List (Query (User m))) (D : Driver P n m)
    (st : Public.State (User m) P) (t : Transcript (User m)) : Prop where
  reg : Regular st.1
  authentic : Wave.Verified D.input st.1
  story : Story qs st.1
  sub : ∀ x ∈ t.log, x ∈ qs
  tail : ∀ e : Entry m, boundary st.1 ≤ e.1 →
    (e ∈ Roster.events qs ↔ e ∈ Roster.events t.log)

theorem Pending.start (D : Driver P n m) (t : Transcript (User m)) :
    Pending t.log D (none,∅) t :=
  ⟨trivial,(fun _ h ↦ nomatch h),(fun _ h ↦ nomatch h),fun _ h ↦ h,fun _ _ ↦ Iff.rfl⟩

theorem Later.absent {g : DAG} (after : Later a g t) (pos : 0 < a)
    (z : Roster.Event (User m)) : (a,z) ∉ Roster.events t.log := by
  have absent := after.search (fun e ↦ decide (e.1 = a)) (fun e he ↦ by
    rw [of_decide_eq_true he]
    exact ⟨pos,le_rfl⟩)
  exact fun mem ↦ List.find?_eq_none.mp absent (a,z) mem (decide_eq_true rfl)

theorem event_cons (v : Query (User m)) (e : Entry m) :
    e ∈ Roster.events (v :: qs) ↔ Roster.item v = some e ∨ e ∈ Roster.events qs := by
  simp only [Roster.events,List.filterMap_cons]
  cases Roster.item v <;> simp [eq_comm]

theorem Pending.step (cur : Pending qs D st (D.run k cut bits st (.ask r next))) :
    let f := D.input.plain k st r
    Pending qs D f.state (D.run k cut bits f.state (D.rest cut bits f r next)) := by
  let f := D.input.plain k st r
  let A := D.rest cut bits f r next
  have mv : Move st.1 f.state.1 (Roster.item (r.record f)) :=
    Move.plain D.input k st cur.reg r
  have trace := cur.tail
  have sub := cur.sub
  rw [D.ask] at trace sub
  refine ⟨mv.reg,cur.authentic.step k r,Story.step D.input k st cur.story r ?_,
    fun _ mem ↦ sub _ (List.mem_cons_of_mem _ mem),?_⟩
  · intro z hz w
    have high : boundary st.1 < boundary f.state.1 := by
      rcases mv.number with ⟨_,zero⟩ | ⟨step,_⟩
      · have no := zero _ hz
        rcases st with ⟨_ | g,used⟩
        · exact (Nat.one_ne_zero no).elim
        exact (Nat.succ_ne_zero _ no).elim
      exact step ▸ Nat.lt_succ_self _
    have pos : 0 < boundary st.1 := by
      rcases st with ⟨_ | g,used⟩ <;> exact Nat.succ_pos _
    have no := Later.absent (D.later k cut bits _ mv.reg A high) pos w
    rw [trace _ le_rfl,Transcript.record,event_cons]
    change Roster.item (r.record f) = some _ ∨ _ ↔ _
    rw [hz,or_iff_left no]
    simp only [Option.some.injEq,Prod.mk.injEq,true_and,eq_comm]
  intro e le
  rw [trace e ((D.input.plain_mono k st r).trans le),Transcript.record,event_cons]
  apply or_iff_right
  intro hit
  rcases mv.number with ⟨_,zero⟩ | ⟨step,z,hz⟩
  · have low := (D.input.plain_mono k st r).trans le
    rw [zero e hit] at low
    rcases st with ⟨_ | g,used⟩ <;> exact (Nat.not_succ_le_zero _ low)
  rw [step,← Option.some.inj (hz.symm.trans hit)] at le
  exact (Nat.lt_irrefl _ le)

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
