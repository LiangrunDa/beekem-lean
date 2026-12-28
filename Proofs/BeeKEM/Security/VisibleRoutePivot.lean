module

public import Proofs.BeeKEM.Security.VisibleRoutePrefix
public import Proofs.BeeKEM.Security.VisibleRouteRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Prefix

open Agreement IdealSecret SingleChallenge
open Veil (Cache blank)

variable {m n : Nat} {Ω : Type} {P : Suite}

private theorem earlier_index {t d : Nat} (lt : t < d) (y x : User m) :
    index t y < index d x := by
  have bound := Nat.mul_le_mul_right (m+1) lt
  rw [Nat.succ_mul] at bound
  unfold index
  exact (Nat.add_lt_add_left y.isLt _).trans_le (bound.trans (Nat.le_add_right ..))

private theorem earlier {a d t : Nat} {x : User m} (lt : t < d) (le : index d x ≤ a)
    (g : Cache (User m) P) (r : Request (User m))
    (next : Response (User m) P n → Strategy (User m) (Response (User m) P n)) :
    route a t g (.ask r next) =
      .ask r (fun y ↦ route a (t+1) (Veil.record g r y) (next y)) := by
  have openAt (y : User m) := (earlier_index lt y x).trans_le le
  rw [route]
  cases r <;> simp only [send,answer,openAt,ite_true]

private theorem later {a d t : Nat} {x : User m} (lt : d < t) (le : a ≤ index d x + 1)
    (g : Cache (User m) P) (s : Strategy (User m) (Response (User m) P n)) :
    route a t g s = VisibleRoute.route g s := by
  induction s generalizing t g with
  | stop => rfl
  | ask r next ih =>
    have skip (y : User m) : ¬ index t y < a :=
      (le.trans (earlier_index lt x y)).not_gt
    have go (y) := ih y (lt.trans (Nat.lt_succ_self _))
    rw [route,VisibleRoute.route]
    cases r <;> simp only [send,answer,skip,ite_false,VisibleRoute.send,VisibleRoute.answer,go]

private theorem at_request (d : Nat) (x : User m) (g : Cache (User m) P)
    (r : Request (User m)) (next : Response (User m) P n → Strategy (User m) (Response (User m) P n))
    (same : r = .compromise x → lit (blank g x) = true) :
    route (index d x+1) d g (.ask r next) = route (index d x) d g (.ask r next) := by
  have laterL := later (n := n) (P := P) (d := d) (x := x) (Nat.lt_succ_self d) le_rfl
  have laterR := later (n := n) (P := P) (d := d) (x := x) (Nat.lt_succ_self d) (Nat.le_succ _)
  rw [route,route]
  simp only [laterL,laterR]
  cases r with
  | compromise y =>
    by_cases eq : y = x
    · subst y
      simp [send,answer,VisibleRoute.send,VisibleRoute.answer,same rfl]
    have ne : index d y ≠ index d x := fun h ↦ eq (Fin.ext (Nat.add_left_cancel h))
    have iff : index d y < index d x + 1 ↔ index d y < index d x := by omega
    simp only [send,answer,iff]
  | _ => rfl

variable (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

local notation "G" => Source.game (D.derived f)

private theorem pivot_execute (d : Nat) (x : User m) (t j : Nat)
    (st : Backend (User m) Ω P) (s : Strategy (User m) (Response (User m) P n))
    {graph : DAG} {qs : List (Query (User m))} (le : t ≤ d) (src : D.Sourced st.1.1)
    (log : Roster.Aligned (D.sample ((G).finish k ω w j st s).1.1) graph qs)
    (diff : (G).execute k ω w j st (route (index d x+1) t st.1.1.project s) ≠
      (G).execute k ω w j st (route (index d x) t st.1.1.project s)) :
    ∃ v, ((G).execute k ω w j st s).log[d-t]? = some (.compromise x v) ∧
      ¬ ∃ i ∈ v, IsUpdate qs i := by
  induction s generalizing t j st with
  | stop => exact (diff rfl).elim
  | ask r next ih =>
    rcases le.eq_or_lt with eq|lt
    · subst t
      have bad : ¬ (r = .compromise x → lit (blank st.1.1.project x) = true) :=
        fun same ↦ diff (congrArg ((G).execute k ω w j st)
          (at_request d x st.1.1.project r next same))
      obtain ⟨rfl,dark⟩ := not_imp.mp bad
      have progress := (prefix_frames (D := D) (f := f) (k := k) (ω := ω) (w := w)
        (j := j) (st := st) (a := .ask (.compromise x) next) (List.append_nil _).symm).progress
      rw [Veil.blank_eq D st.1.1 k x] at dark
      refine ⟨st.1.1.inbox x,by rw [Nat.sub_self]; rfl,?_⟩
      exact mt (lit_iff (k := k) D progress.extendsSample log x).mpr dark
    let a := (G).call k ω st r (resulting r (w j))
    have keep : Veil.record st.1.1.project r a.reply = a.state.1.1.project :=
      Veil.call D f k ω st r (w j) src
    have sourced : D.Sourced a.state.1.1 := by
      dsimp only [a,resulting]
      rw [(D.derived_step f k ω st r (w j)).1]
      exact (D.call_progress k ω st r _).sourced src
    have tail : (G).execute k ω w (j+r.cost) a.state
          (route (index d x+1) (t+1) a.state.1.1.project (next a.reply)) ≠
        (G).execute k ω w (j+r.cost) a.state
          (route (index d x) (t+1) a.state.1.1.project (next a.reply)) := by
      intro same
      apply diff
      rw [earlier lt (Nat.le_succ (index d x)),earlier lt (x := x) le_rfl,
        Game.execute,Game.execute]
      rw [← keep] at same
      exact congrArg (fun z ↦ z.record r a) same
    obtain ⟨v,atv,dark⟩ := ih a.reply (t+1) (j+r.cost) a.state lt sourced log tail
    refine ⟨v,?_,dark⟩
    rw [show d-t = d-(t+1)+1 by omega,Game.execute]
    exact atv

theorem pivot (A : Veil.Player (User m) P n) (d : Nat) (x : User m)
    (diff : (G).run (run (index d x + 1) A) k w ω ≠ (G).run (run (index d x) A) k w ω) :
    ∃ s, ((G).run A k w ω).log[d]? = some (.compromise x s) ∧
      ¬ ∃ i ∈ s, IsUpdate ((G).run A k w ω).log i :=
  pivot_execute D f k ω w d x 0 0 ((G).init k ω).1 (A ((G).init k ω).2)
    (Nat.zero_le d) (D.empty_sourced _) (Roster.aligned_derived D k ω w A f) diff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Prefix
