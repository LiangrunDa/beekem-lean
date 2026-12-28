module

public import Proofs.BeeKEM.Security.VisibleRouteSecretRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Secret

open Agreement IdealSecret SingleChallenge
open Prefix (index index_lt)

variable {P : Suite} {m n : Nat} {Ω : Type} (fill : P.SK)

private theorem earlier {d t a : Nat} {x : User m} (lt : t < d) (le : index d x ≤ a)
    (r : Request (User m)) (y : Response (User m) P n) : reply fill a t r y = y := by
  cases r with
  | compromise u =>
    have openAt : index t u < a :=
      (index_lt lt u).trans_le ((Nat.le_add_right _ _).trans le)
    rcases y with y|_
    · cases y <;> simp [reply,openAt]
    · rfl
  | _ => rfl

private theorem later {d t : Nat} (lt : d < t) (x : User m)
    (s : Strategy (User m) (Response (User m) P n)) :
    adapt fill (index d x+1) t s = adapt fill (index d x) t s := by
  induction s generalizing t with
  | stop => rfl
  | ask r next ih =>
    have same (y : Response (User m) P n) :
        reply fill (index d x+1) t r y = reply fill (index d x) t r y := by
      cases r with
      | compromise u =>
        have gt : index d x < index t u := (index_lt lt x).trans_le (Nat.le_add_right ..)
        rcases y with y|_
        · cases y <;> simp [reply,gt.not_gt,gt.not_ge]
        · rfl
      | _ => rfl
    rw [adapt,adapt]
    congr 1
    funext y
    rw [same]
    exact ih _ (lt.trans (Nat.lt_succ_self _))

variable (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

local notation "G" => Source.game (D.derived f)

private theorem at_request (st : Backend (User m) Ω P) (r : Request (User m))
    (b : Bool) (d : Nat) (x : User m) (src : D.Sourced st.1.1)
    (diff : let y := ((G).call k ω st r (resulting r b)).reply
            reply fill (index d x+1) d r y ≠ reply fill (index d x) d r y) :
    r = .compromise x ∧ lit (D.snapshot st.1.1 k x) = false ∧
      (D.keys st.1.1.seed).sk (D.initial st.1.1.seed x) ≠ fill := by
  cases r with
  | compromise u =>
    change reply fill (index d x+1) d (.compromise u) (.inl (.snapshot (D.snapshot st.1.1 k u))) ≠
      reply fill (index d x) d (.compromise u) (.inl (.snapshot (D.snapshot st.1.1 k u))) at diff
    have same : u = x := by
      by_contra ne
      have skip : index d u ≠ index d x := fun eq ↦ ne (Prefix.index_inj eq).2
      have iff : index d u < index d x+1 ↔ index d u < index d x := by omega
      exact diff (by simp only [reply,iff])
    subst u
    have dark : lit (D.snapshot st.1.1 k x) = false := by
      apply Bool.eq_false_iff.mpr
      intro litKey
      exact diff (by simp [reply,litKey])
    refine ⟨rfl,dark,fun key ↦ diff ?_⟩
    have same : Redact.cover fill 0 (D.snapshot st.1.1 k x).held = (D.snapshot st.1.1 k x).held := by
      rw [VisibleRoute.repeated D st.1.1 x src dark]
      simp [Redact.cover,key]
    simp [reply,dark,same]
  | _ => exact (diff rfl).elim

private theorem pivot_execute (d : Nat) (x : User m) (t j : Nat)
    (st : Backend (User m) Ω P) (s : Strategy (User m) (Response (User m) P n))
    {graph : DAG} {qs : List (Query (User m))} (le : t ≤ d) (src : D.Sourced st.1.1)
    (seed : st.1.1.seed = ω.1)
    (log : Roster.Aligned (D.sample ((G).finish k ω w j st s).1.1) graph qs)
    (diff : (G).execute k ω w j st (adapt fill (index d x+1) t s) ≠
      (G).execute k ω w j st (adapt fill (index d x) t s)) :
    (D.keys ω.1).sk (D.initial ω.1 x) ≠ fill ∧
      ∃ v, ((G).execute k ω w j st s).log[d-t]? = some (.compromise x v) ∧
        ¬ ∃ i ∈ v, IsUpdate qs i := by
  induction s generalizing t j st with
  | stop => exact (diff rfl).elim
  | ask r next ih =>
    let a := (G).call k ω st r (resulting r (w j))
    have tail : (G).execute k ω w (j+r.cost) a.state
          (adapt fill (index d x+1) (t+1) (next (reply fill (index d x+1) t r a.reply))) ≠
        (G).execute k ω w (j+r.cost) a.state
          (adapt fill (index d x) (t+1) (next (reply fill (index d x) t r a.reply))) := by
      intro same
      apply diff
      rw [adapt,adapt,Game.execute,Game.execute]
      exact congrArg (fun z ↦ z.record r a) same
    rcases le.eq_or_lt with eq|lt
    · subst t
      have changed : reply fill (index d x+1) d r a.reply ≠ reply fill (index d x) d r a.reply := by
        intro same
        apply tail
        rw [same,later fill (Nat.lt_succ_self d)]
      obtain ⟨rfl,dark,ne⟩ := at_request fill D f k ω st r (w j) d x src changed
      rw [seed] at ne
      have progress := (prefix_frames (D := D) (f := f) (k := k) (ω := ω) (w := w)
        (j := j) (st := st) (a := .ask (.compromise x) next) (List.append_nil _).symm).progress
      refine ⟨ne,st.1.1.inbox x,by rw [Nat.sub_self]; rfl,?_⟩
      exact mt (lit_iff (k := k) D progress.extendsSample log x).mpr (Bool.eq_false_iff.mp dark)
    rw [earlier fill lt (Nat.le_succ (index d x)),earlier fill lt (x := x) le_rfl] at tail
    have step : D.Progress st.1.1 a.state.1.1 := by
      dsimp only [a,resulting]
      rw [(D.derived_step f k ω st r (w j)).1]
      exact D.call_progress k ω st r _
    obtain ⟨ne,v,atv,dark⟩ := ih a.reply (t+1) (j+r.cost) a.state lt (step.sourced src)
      (step.seed.trans seed) log tail
    refine ⟨ne,v,?_,dark⟩
    rw [show d-t = d-(t+1)+1 by omega,Game.execute]
    exact atv

theorem pivot (A : Veil.Player (User m) P n) (d : Nat) (x : User m)
    (diff : (G).run (player fill (index d x + 1) A) k w ω ≠
      (G).run (player fill (index d x) A) k w ω) :
    (D.keys ω.1).sk (D.initial ω.1 x) ≠ fill ∧
      ∃ s, ((G).run A k w ω).log[d]? = some (.compromise x s) ∧
        ¬ ∃ i ∈ s, IsUpdate ((G).run A k w ω).log i :=
  pivot_execute fill D f k ω w d x 0 0 ((G).init k ω).1 (A ((G).init k ω).2)
    (Nat.zero_le d) (D.empty_sourced _) rfl (Roster.aligned_derived D k ω w A f) diff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Secret
