module

public import Proofs.BeeKEM.Security.VisibleRouteHistory
public import Proofs.BeeKEM.Security.VisibleRouteLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute

open IdealSecret SingleChallenge Agreement

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
    {v : BeeKEM.Sample U P} {g : DAG} {qs : List (Query U)}

theorem cost (u : Veil.Cache U P) (r : Request U) : (send u r).cost = r.cost := by
  cases r with
  | compromise => rw [send]; split <;> rfl
  | _ => rfl

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

local notation "G" => Source.game (D.derived f)

theorem step (st : Backend U Ω P) (r : Request U) (b : Bool)
    (later : Extends (D.sample st.1.1) v) (log : Roster.Aligned v g qs) :
    let a := (G).call k ω st r (resulting r b)
    let t := send st.1.1.project r
    let y := (G).call k ω st t (resulting t b)
    y.state = a.state ∧ y.autoWin = a.autoWin ∧
      answer st.1.1.project r y.reply = strip r a.reply ∧
      t.record y = rewriteQuery qs (r.record a) := by
  cases r with
  | compromise x =>
    have eq := Veil.blank_eq D st.1.1 k x
    have seen : lit (Veil.blank st.1.1.project x) = lit (D.snapshot st.1.1 k x) := by
      rw [eq]; rfl
    have test := lit_iff (k := k) D later log x
    dsimp only [send,answer]
    rw [seen]
    split
    · rename_i yes
      refine ⟨rfl,rfl,?_,?_⟩
      · change Sum.inl (Reply.snapshot (D.snapshot st.1.1 k x)) =
          strip (.compromise x) (.inl (.snapshot (D.snapshot st.1.1 k x)))
        rw [strip,ite_eq_left yes]
      change Query.compromise x (st.1.1.inbox x) = rewriteQuery qs (.compromise x (st.1.1.inbox x))
      rw [rewriteQuery,ite_eq_left (test.mp yes)]
    · rename_i no
      refine ⟨?_,?_,?_,?_⟩
      · rcases st with ⟨⟨⟨_,_|_⟩,_⟩,_⟩ <;> rfl
      · rcases st with ⟨⟨⟨_,_|_⟩,_⟩,_⟩ <;> rfl
      · change Sum.inl (Reply.snapshot (Veil.blank st.1.1.project x)) =
          strip (.compromise x) (.inl (.snapshot (D.snapshot st.1.1 k x)))
        rw [strip,ite_eq_right no,eq]
      change _ = rewriteQuery qs (.compromise x (st.1.1.inbox x))
      rw [rewriteQuery,ite_eq_right (mt test.mpr no)]
      rcases st with ⟨⟨⟨_,_|_⟩,_⟩,_⟩ <;> rfl
  | _ => exact ⟨rfl,rfl,rfl,rfl⟩

noncomputable def relabel (qs : List (Query U)) (t : Transcript U) : Transcript U :=
  {t with log := t.log.map (rewriteQuery qs)}

omit [DecidableEq U] in
theorem record {S R : Type} {r t : Request U} {y a : Answer S R} {x z : Transcript U}
    (auto : y.autoWin = a.autoWin) (label : t.record y = rewriteQuery qs (r.record a))
    (tail : x = relabel qs z) : x.record t y = relabel qs (z.record r a) := by
  simp only [tail,Transcript.record,relabel,auto,List.map_cons,label]

theorem execute (j : Nat) (st : Backend U Ω P) (a : Strategy U (Response U P n))
    (src : D.Sourced st.1.1)
    (log : Roster.Aligned (D.sample ((G).finish k ω w j st (cap a)).1.1) g qs) :
    (G).execute k ω w j st (route st.1.1.project a) =
      relabel qs ((G).execute k ω w j st (cap a)) := by
  induction a generalizing j st with
  | stop => rfl
  | ask r next ih =>
    let a := (G).call k ω st r (resulting r (w j))
    let t := send st.1.1.project r
    let y := (G).call k ω st t (resulting t (w j))
    have later := (prefix_frames (D := D) (f := f) (k := k) (ω := ω) (w := w)
      (j := j) (st := st) (a := cap (.ask r next)) (List.append_nil _).symm).progress
    obtain ⟨state,auto,eq,label⟩ := step D f k ω st r (w j) later.extendsSample log
    have keep : Veil.record st.1.1.project t y.reply = a.state.1.1.project := by
      dsimp only [y,t]
      rw [Veil.call D f k ω st _ (w j) src,state]
    have sourced : D.Sourced a.state.1.1 := by
      dsimp only [a,resulting]
      rw [(D.derived_step f k ω st r (w j)).1]
      exact (D.call_progress k ω st r _).sourced src
    rw [route,cap,Game.execute,Game.execute]
    refine record auto label ?_
    change (G).execute k ω w (j+t.cost) y.state
      (route (Veil.record st.1.1.project t y.reply)
        (next (answer st.1.1.project r y.reply))) =
      relabel qs ((G).execute k ω w (j+r.cost) a.state (cap (next (strip r a.reply))))
    rw [keep]
    dsimp only [y,t]
    rw [state,eq,cost]
    exact ih _ _ _ sourced log

theorem actual (A : Veil.Player U P n) :
    (G).run (run A) k w ω = project ((G).run (limit A) k w ω) :=
  execute D f k ω w 0 ((G).init k ω).1 (A ((G).init k ω).2) (D.empty_sourced _)
    (Roster.aligned_derived D k ω w (limit A) f)

theorem score (A : Veil.Player U P n) (b : Bool) :
    Game.Accept k b ((G).run (run A) k w ω) ↔ Game.Accept k b ((G).run (limit A) k w ω) := by
  rw [actual,accept]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute
