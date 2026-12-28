module

public import Proofs.BeeKEM.Security.VisibleRoutePrefix
public import Proofs.BeeKEM.Security.VisibleRouteRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Prefix

open IdealSecret SingleChallenge Agreement

variable {m n : Nat} {Ω : Type} {P : Suite}

def trim (a d : Nat) :
    Request (User m) → Response (User m) P n → Response (User m) P n
  | .compromise x, y => if index d x < a then y else VisibleRoute.strip (.compromise x) y
  | _, y => y

def cap (a d : Nat) :
    Strategy (User m) (Response (User m) P n) → Strategy (User m) (Response (User m) P n)
  | .stop b => .stop b
  | .ask r next => .ask r fun y ↦ cap a (d+1) (next (trim a d r y))

def limit (a : Nat) (A : Veil.Player (User m) P n) : Veil.Player (User m) P n :=
  fun y ↦ cap a 0 (A y)

section

variable {U : Type} {qs : List (Query U)}

private theorem twice (r : Query U) : rewriteQuery qs (rewriteQuery qs r) = rewriteQuery qs r := by
  cases r with
  | compromise =>
    rw [rewriteQuery]
    split
    · rename_i up
      rw [rewriteQuery,ite_eq_left up]
    · rfl
  | _ => rfl

private theorem events (qs : List (Query U)) (t : Transcript U) :
    Roster.events (relabel qs t).log = Roster.events t.log := by
  have eq : Roster.item ∘ rewriteQuery qs = Roster.item := by
    funext r
    cases r with
    | compromise => simp only [Function.comp_apply,rewriteQuery]; split <;> rfl
    | _ => rfl
  simp only [relabel,Roster.events,List.filterMap_map,eq]

private theorem project_eq {s t : Transcript U} (eq : relabel t.log s = relabel t.log t) :
    project s = project t := by
  have ops : Roster.events s.log = Roster.events t.log := by
    rw [← events t.log s,eq,events]
  have updates (x : U) (i : Nat) : Query.update x i ∈ s.log ↔ Query.update x i ∈ t.log := by
    rw [← Roster.update_log,← Roster.update_log,ops]
  have labels : rewriteQuery s.log = rewriteQuery t.log := by
    funext r
    cases r with
    | compromise x v =>
      have seen : (∃ i ∈ v, IsUpdate s.log i) ↔ ∃ i ∈ v, IsUpdate t.log i := by
        simp only [IsUpdate,updates]
      rw [rewriteQuery,rewriteQuery]
      split
      · rename_i yes
        rw [ite_eq_left (seen.mp yes)]
      · rename_i no
        rw [ite_eq_right (mt seen.mpr no)]
    | _ => rfl
  unfold project
  rw [labels]
  exact eq

private theorem record {S R : Type} {r t : Request U} {y e : Answer S R} {x z : Transcript U}
    (auto : y.autoWin = e.autoWin)
    (label : rewriteQuery qs (t.record y) = rewriteQuery qs (r.record e))
    (tail : relabel qs x = relabel qs z) :
    relabel qs (x.record t y) = relabel qs (z.record r e) := by
  let add (q : Query U) (b : Bool) (s : Transcript U) : Transcript U :=
    {s with log := q :: s.log, autoWin := b || s.autoWin}
  change add (rewriteQuery qs (t.record y)) y.autoWin (relabel qs x) =
    add (rewriteQuery qs (r.record e)) e.autoWin (relabel qs z)
  rw [label,auto,tail]
end

variable {v : BeeKEM.Sample (User m) P} {g : DAG} {qs : List (Query (User m))}
    (a : Nat) (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

local notation "G" => Source.game (D.derived f)

private theorem send_cost (d : Nat) (u : Veil.Cache (User m) P) (r : Request (User m)) :
    (send a d u r).cost = r.cost := by
  cases r with
  | compromise =>
    rw [send]
    split
    · rfl
    exact VisibleRoute.cost _ _
  | _ => rfl

private theorem step (d : Nat) (st : Backend (User m) Ω P) (r : Request (User m)) (b : Bool)
    (later : Extends (D.sample st.1.1) v) (log : Roster.Aligned v g qs) :
    let e := (G).call k ω st r (resulting r b)
    let t := send a d st.1.1.project r
    let y := (G).call k ω st t (resulting t b)
    y.state = e.state ∧ y.autoWin = e.autoWin ∧
      answer a d st.1.1.project r y.reply = trim a d r e.reply ∧
      rewriteQuery qs (t.record y) = rewriteQuery qs (r.record e) := by
  cases r with
  | compromise x =>
    by_cases openAt : index d x < a
    · simp [send,answer,trim,openAt]
    obtain ⟨state,auto,eq,label⟩ := VisibleRoute.step D f k ω st (.compromise x) b later log
    simp only [send,answer,trim,openAt,ite_false]
    exact ⟨state,auto,eq,(congrArg (rewriteQuery qs) label).trans (twice _)⟩
  | _ => exact ⟨rfl,rfl,rfl,rfl⟩

private theorem execute (d j : Nat) (st : Backend (User m) Ω P)
    (s : Strategy (User m) (Response (User m) P n)) (src : D.Sourced st.1.1)
    (log : Roster.Aligned (D.sample ((G).finish k ω w j st (cap a d s)).1.1) g qs) :
    relabel qs ((G).execute k ω w j st (route a d st.1.1.project s)) =
      relabel qs ((G).execute k ω w j st (cap a d s)) := by
  induction s generalizing d j st with
  | stop => rfl
  | ask r next ih =>
    let e := (G).call k ω st r (resulting r (w j))
    let t := send a d st.1.1.project r
    let y := (G).call k ω st t (resulting t (w j))
    have later := (prefix_frames (D := D) (f := f) (k := k) (ω := ω) (w := w)
      (j := j) (st := st) (a := cap a d (.ask r next)) (List.append_nil _).symm).progress
    obtain ⟨state,auto,eq,label⟩ := step a D f k ω d st r (w j) later.extendsSample log
    have keep : Veil.record st.1.1.project t y.reply = e.state.1.1.project := by
      dsimp only [y,t]
      rw [Veil.call D f k ω st _ (w j) src,state]
    have sourced : D.Sourced e.state.1.1 := by
      dsimp only [e,resulting]
      rw [(D.derived_step f k ω st r (w j)).1]
      exact (D.call_progress k ω st r _).sourced src
    rw [route,cap,Game.execute,Game.execute]
    refine record auto label ?_
    change relabel qs ((G).execute k ω w (j+t.cost) y.state
      (route a (d+1) (Veil.record st.1.1.project t y.reply)
        (next (answer a d st.1.1.project r y.reply)))) =
      relabel qs ((G).execute k ω w (j+r.cost) e.state (cap a (d+1) (next (trim a d r e.reply))))
    rw [keep]
    dsimp only [y,t]
    rw [state,eq,send_cost]
    exact ih _ _ _ _ sourced log

theorem actual (A : Veil.Player (User m) P n) :
    project ((G).run (run a A) k w ω) = project ((G).run (limit a A) k w ω) :=
  project_eq (execute a D f k ω w 0 0 ((G).init k ω).1 (A ((G).init k ω).2) (D.empty_sourced _)
    (Roster.aligned_derived D k ω w (limit a A) f))

theorem score (A : Veil.Player (User m) P n) (b : Bool) :
    Game.Accept k b ((G).run (run a A) k w ω) ↔ Game.Accept k b ((G).run (limit a A) k w ω) := by
  rw [← VisibleRoute.accept,actual,VisibleRoute.accept]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Prefix
