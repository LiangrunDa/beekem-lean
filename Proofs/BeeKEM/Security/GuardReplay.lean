module

public import Proofs.BeeKEM.Security.GuardMachine
public import Proofs.BeeKEM.Security.GuardAverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated.Guard

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

variable {i : Slot q}

def judge (k : Nat) : Option (Transcript Bool) → Bool
  | none => false
  | some tr => verdict k tr

theorem judge_iff (k : Nat) (a : Option (Transcript Bool)) :
    judge k a = true ↔ ∃ tr, a = some tr ∧ Game.Accept k true tr := by
  cases a <;> simp [judge, verdict, Game.Accept, Cost.check_iff]

def replay (e : P.SK ↪ Bits n) (u : Bool) (r : Earlier i) (fill : P.SK)
    (A : Game.Player Bool (Pair.Response P n)) (k : Nat) :
    Replay P (Side (Draw P q) n (i.val+1)) Bool n 2 where
  encode := e
  fill := fill
  recover z _ _ vs := some fun c ↦
    judge k ((machine u r z.1 vs).guarded k i.val (Position.extend z.2 (e fill))
      (e fill) c (other e i z.1) (pick u r z.1 vs) (give z.1) A)
  check := id

abbrev Programs (P : Suite) (n q : Nat) := ∀ i : Slot q, Bool → Earlier i →
  Replay P (Side (Draw P q) n (i.val+1)) Bool n 2

def programs (e : P.SK ↪ Bits n) (fill : P.SK) (A : Game.Player Bool (Pair.Response P n))
    (k q : Nat) : Programs P n q :=
  fun _ u r ↦ replay e u r fill A k

variable {K : Keys P} {u : Bool} {r : Earlier i} {x : Sample P i}
    {tail : Fork.Tail P n} (e : P.SK ↪ Bits n) (k : Nat)

theorem guarded (v : Valid K (world K u r x)) (side : Valid K x.1.2)
    (ok : Series.PolicyOpen tail)
    (queries : Game.QueryBound (Series.player tail) (q+1))
    (t : Nat → Bits n) (dummy z : Bits n) :
    let D := generate q K e
    let w := world K u r x
    (D.publicInputs w).guarded k i.val t dummy z (fun p _ ↦ D.rootOutput w p)
        (choose w u i r) (give x.1.2) (Series.player tail) =
      (machine u r x.1.2 (shown i x)).guarded k i.val t dummy z
        (other e i x.1.2) (pick u r x.1.2 (shown i x)) (give x.1.2) (Series.player tail) := by
  intro D w
  have many := (Series.open_real_bounded D w k ok queries).roots_mono
    (fun _ h ↦ peer_mem K e w h)
  rw [pick_eq side]
  exact many.guarded_eq (machine_initial side e) (machine_patch v side e) (machine_held side e)
    (other_eq (x := adjusted u r x) v e) t dummy z

theorem event_iff (fill : P.SK) (v : Valid K (world K u r x)) (side : Valid K x.1.2)
    (ok : Series.PolicyOpen tail)
    (queries : Game.QueryBound (Series.player tail) (q+1)) (schedule : Series.Scheduled u tail)
    (b : Bool) (t : Position.Prefix (Bits n) (i.val+1)) (z : Bits n) :
    ((world K u r x, t), z) ∈ partSingle K e (Series.player tail) k u i r b ↔
      (attach x t, z) ∈ (replay e u r fill (Series.player tail) k).event (width i) b := by
  refine (partSingle_guard K e k u i r b (world K u r x) t (e fill) z (e x.1.1.2.2)
    ok queries schedule (selected_key (x := adjusted u r x) v e) (available u r x side)).trans ?_
  have g := guarded e k v side ok queries (Position.extend t (e fill)) (e fill)
    (if b then e x.1.1.2.2 else z)
  dsimp only at g
  rw [g, ← judge_iff]
  rfl

end Proofs.BeeKEM.Security.Live.Repeated.Guard
