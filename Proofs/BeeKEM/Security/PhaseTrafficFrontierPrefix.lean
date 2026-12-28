module

public import Proofs.BeeKEM.Security.PhaseTrafficFrontierMain
public import Proofs.BeeKEM.Security.PhaseLearningSteadyRoster

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

open Learning (Replayed Ground EqualAt)
open SingleChallenge IdealSecret

variable {U Ω R S : Type} {P : Suite} {n : Nat}

def truncate (a : Strategy U R) : Nat → Strategy U R
  | 0 => .stop false
  | d+1 => match a with
    | .stop b => .stop b
    | .ask req go => .ask req fun y ↦ truncate (go y) d

theorem truncate_log (G : Game U Ω S R) (k : Nat) (ω : Ω) (w : Nat → Bool) (n : Nat)
    (j : Nat) (s : S) (a : Strategy U R) :
    (G.execute k ω w j s (truncate a n)).log = (G.execute k ω w j s a).log.take n := by
  induction n generalizing j a s with
  | zero => simp [truncate, Game.execute]
  | succ n ih =>
    cases a with
    | stop => rfl
    | ask req go =>
      simp only [truncate,Game.execute,Transcript.record,List.take_succ_cons,ih]

theorem run_take (G : Game U Ω S R) (A : Game.Player U R) (k : Nat) (ω : Ω)
    (w : Nat → Bool) (l : Nat) :
    (G.run (fun y ↦ truncate (A y) l) k w ω).log = (G.run A k w ω).log.take l :=
  truncate_log G k ω w l 0 _ _

theorem past_zero (g : DAG) : g.past 0 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ old ↦ Nat.not_lt_zero _ (g.ranked old)

theorem dag_eq {g h : DAG} (same : ∀ e, 0 < e → g.past e = h.past e) : g = h := by
  have eq : g.past = h.past := by
    funext l
    cases l with
    | zero => rw [past_zero, past_zero]
    | succ l => exact same _ (Nat.succ_pos _)
  cases g
  cases h
  dsimp only at eq
  cases eq
  rfl

theorem full (xs : List (Query (User m))) (late : ∀ z ∈ xs, issued z ≤ i.val) :
    throughRow i xs = xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    have off : ¬ endsAt i z = true :=
      fun h ↦ (late _ List.mem_cons_self).not_gt (Nat.lt_of_succ_le ((endsAt_iff i z).mp h).symm.le)
    rw [throughRow,ite_eq_right off,ih (fun y mem ↦ late y (List.mem_cons_of_mem _ mem))]

abbrev decode (xs : List (Query (User m))) := Learning.Journal.decode (Learning.Journal.key xs)

theorem reconstructed (log : Replayed t) : t.dag = decode t.log := by
  apply dag_eq
  intro l pos
  classical
  let N := t.log.toFinset.sup issued
  let u : Wide.Slot (N+l) := ⟨N+l,Nat.lt_succ_self _⟩
  have large : ∀ z ∈ t.log, issued z ≤ u.val := fun _ mem ↦
    (Finset.le_sup (f := issued) (List.mem_toFinset.mpr mem)).trans (Nat.le_add_right N l)
  rw [log.decoded u l pos ((Nat.le_add_left l N).trans (Nat.le_succ _)),full _ large]

def Faithful (t : Transcript (User m)) : Prop :=
  Replayed t ∧ ∀ {q} (i : Wide.Slot q), ∃ v, Replayed v ∧ v.log = throughRow i t.log

theorem faithful_derived (D : Data (User m) Ω P n) (f : Transform Ω n)
    (A : Wide.Player P n m) (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n)) :
    Faithful (Public.visible ((D.derived f).game.run A k w ω)) := by
  refine ⟨.derived D f A k w ω.1 ω.2,?_⟩
  intro q i
  let xs := ((D.derived f).game.run A k w ω).log
  let len := (throughRow i xs).length
  let B : Wide.Player P n m := fun y ↦ truncate (A y) len
  refine ⟨_,Replayed.derived D f B k w ω.1 ω.2,?_⟩
  change ((D.derived f).game.run (fun y ↦ truncate (A y) len) k w ω).log = throughRow i xs
  rw [run_take]
  obtain ⟨tail,eq⟩ := through_prefix i xs
  change xs.take (throughRow i xs).length = throughRow i xs
  exact calc
    _ = (throughRow i xs ++ tail).take (throughRow i xs).length := congrArg (List.take _) eq.symm
    _ = _ := List.take_left

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
