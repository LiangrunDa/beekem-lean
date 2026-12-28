module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsBound
public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open List Wide Wide.Select Phase.Renew.BranchRule

variable {m q k n : Nat} {g d : DAG} {front qs : List (Query (User m))}
    {R : Phase.Renew.Policy m}

theorem StableLog.localRule (ok : StableLog g d front qs)
    (rule : LocalRule R d qs) : LocalRule R g front := by
  obtain ⟨tail,eq⟩ := ok.prefix
  intro pre r post cut
  have duty := rule pre r (post ++ tail) (by rw [← eq,cut,List.append_assoc,List.cons_append])
  cases r with
  | update a i =>
    intro pos
    have published : Query.update a i ∈ front := by rw [cut]; simp
    have old : i ∈ generated front := mem_generated.mpr ⟨pos,_,Roster.update_log.mpr published⟩
    have active : Roster.active d (pre ++ [.update a i]) i =
        Roster.active g (pre ++ [.update a i]) i :=
      active_eq (fun j hj ↦ (ok.same j (ok.at_event old hj)).symm) (fun _ _ ↦ rfl)
    dsimp only [Permit,Submit] at duty
    rw [active,← ok.same i old] at duty
    exact duty pos
  | _ => exact duty

namespace Observe.Windows

open IdealSecret SingleChallenge
open Phase.Traffic.Bands (truncate run_take)
open Phase.Learning.BatchFit.Prune.Polar.Stagger (Routes Dispatch)

variable {P : Suite} {Ω : Type}
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n m) (b : Bool)

theorem of_rule (q : Nat)
    (rule : LocalRule R ((D.derived f).game.run A k w ω).dag ((D.derived f).game.run A k w ω).log) :
    Passes q ((D.derived f).game.run A k w ω).log := by
  intro log sub d _ safe
  let B : Wide.Player P n m := fun y ↦ truncate (A y) log.length
  let v := (D.derived f).game.run B k w ω
  have logged : v.log = log :=
    (run_take (D.derived f).game A k ω w log.length).trans (prefix_iff_eq_take.mp sub).symm
  have graph : v.dag = replay v.log := replay_derived D k ω w B f
  have cut : v.log <+: ((D.derived f).game.run A k w ω).log := by rwa [logged]
  have localOK : LocalRule R v.dag v.log :=
    (stable_derived_of_prefix D f k ω w B A cut).localRule rule
  have valid : BeePred v.dag d v.log := by rwa [graph,logged]
  have time := Common.Pack.serial_derived D f B k w ω
  have actual := Timing.actual_derived D k ω w B f
  have trace := localOK.trace time (Phase.Opening.chronology D f B k w ω) actual
  rw [← logged,ready_iff graph]
  exact Common.clear_iff.mpr ⟨_,trace.valid time actual valid⟩

theorem of_allowed (q : Nat) (ok : Allowed R A) :
    Passes q ((D.derived f).game.run A k w ω).log :=
  of_rule D f k ω w A q (ok.localRule D f k w ω)

theorem of_routes (q : Nat) (ok : Routes A) :
    Passes q ((D.derived f).game.run A k w ω).log := by
  obtain ⟨_,C,_,_,log,track⟩ := ok.reached D f k w ω
  have rule := track.permitted
  rw [← log] at rule
  exact of_rule D f k ω w A q rule

theorem Passes.before (ok : Passes q qs) (pre : front <+: qs) : Passes q front :=
  fun _ sub ↦ ok _ (sub.trans pre)

open Wide.Select.Meter (Actor)

theorem compile_prefix {U X S T σ : Type} (G : Game U X S T)
    (C : Actor U T σ) (k : Nat) (ω : X) (w : Nat → Bool)
    (q d : Nat) (le : q ≤ d) (j : Nat) (s : S) (x : σ) :
    (G.execute k ω w j s (C.compile q x)).log <+:
      (G.execute k ω w j s (C.compile d x)).log := by
  induction q generalizing d j s x with
  | zero => exact List.nil_prefix
  | succ q ih =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    simp only [Actor.compile]
    cases h : (C.move x).value with
    | inl => exact prefix_refl _
    | inr r =>
      simp only [Game.execute,Transcript.record]
      exact List.cons_prefix_cons.mpr ⟨rfl,ih d (Nat.le_of_succ_le_succ le) _ _ _⟩

theorem dispatch_prefix (C : Dispatch P n m) (l : Nat) :
    ((D.derived f).game.run (C.machine.player l) k w ω).log <+:
      ((D.derived f).game.run C.player k w ω).log := by
  let G := (D.derived f).game
  let a := G.init k ω
  let t := (C.issue a.2).value
  let x := (t.machine.boot a.2).value
  change (G.execute k ω w 0 a.1 (C.machine.compile l (t,x))).log <+:
    (G.execute k ω w 0 a.1 (t.player a.2)).log
  rw [C.agree,← t.machine_player (q := l + t.budget) (Nat.le_add_left _ _)]
  exact compile_prefix G t.machine k ω w _ _ (Nat.le_add_right _ _) _ _ _

theorem of_dispatch (C : Dispatch P n m) (l q : Nat) :
    Passes q ((D.derived f).game.run (C.machine.player l) k w ω).log :=
  (of_routes D f k ω w _ q C.routes).before (dispatch_prefix D f k ω w C l)

theorem preserved (C : Dispatch P n m) (q : Nat) :
    (D.derived f).game.run (guarded q (C.machine.player (q+1)) b) k w ω =
      (D.derived f).game.run (C.machine.player (q+1)) k w ω :=
  (unchanged D f k ω w _ b (C.machine.queryBound (q+1))).mpr
    (of_dispatch D f k ω w C _ _)

theorem no_stops (C : Dispatch P n m) (q : Nat) :
    let t := (D.derived f).game.run (C.machine.player (q+1)) k w ω
    (audit q t.log).value = true ∧ (stopped q k t.log).value = false := by
  have short := C.machine.queryBound (q+1)
  refine ⟨(audit_run D f k ω w _ true short).mpr (preserved D f k ω w true C q),?_⟩
  apply Bool.eq_false_iff.mpr
  intro stopped
  have less := ((stopped_iff D f k ω w _ true short).mp stopped).1
  have eq := preserved D f k ω w true C q
  unfold guarded at eq
  rw [eq] at less
  exact Nat.lt_irrefl _ less

end Observe.Windows

end Proofs.BeeKEM.Security.Live.Agreement
