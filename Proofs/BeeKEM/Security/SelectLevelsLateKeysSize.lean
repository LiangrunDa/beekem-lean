module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysMatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (c : Nat)

def bySize (v : Observe.State U) : Request U → Response U P n → Response U P n
  | .compromise x, .inl (.snapshot z) =>
    if z.held.length ≤ rotations v.log z.seen x c then .inl (.snapshot z)
    else Redact.deliver fill (Veil.quiet U) 0 (.compromise x) (.inl (.snapshot z))
  | _, y => y

def rewriteReplies (v : Observe.State U) :
    Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop t => .stop t
  | .ask r next => .ask r (fun y ↦ rewriteReplies (Observe.step v r).value
      (next (bySize fill c v r y)))

def sanitize (A : Player U P n) : Player U P n :=
  fun y ↦ rewriteReplies fill c Observe.start (A y)

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem progress (j : Nat) (st : Backend U Ω P) (a : Strategy U (Response U P n)) :
    D.Progress st.1.1 ((D.derived f).game.finish k ω w j st a).1.1 := by
  induction a generalizing st j with
  | stop => exact .refl _ _
  | ask r next ih =>
    dsimp only [Game.finish]
    apply Data.Progress.trans _ (ih _ _ _)
    rw [(D.derived_step f k ω st r (w j)).1]
    exact D.call_progress k ω st r _

variable (E : Data (User m) Ω P n) (i : Slot q)

theorem decision {t v : Observe.State (User m)} (eq : Match t v)
    {x : User m} {z : Snapshot (User m) P} {g : DAG} {back : List (Query (User m))}
    {y : BeeKEM.Sample (User m) P} {seed : Ω}
    (full : Roster.Aligned y g ((v.log ++ [.compromise x z.seen]) ++ back))
    (cap : Archive.Captured E seed y k x z) (age : Stable z.seen back)
    (see : view t x = z.seen) :
    deliver fill (allow k i) t (.compromise x) (n := n) (.inl (.snapshot z)) =
      bySize fill (i.val+1) v (.compromise x) (.inl (.snapshot z)) := by
  have len := by_length full cap (i.val+1)
  rw [age.count,unchanged_count] at len
  have allowed := permit k i t x
  rw [unchanged_count,eq.count,see] at allowed
  by_cases good : (allow k i t x).value = true
  · rw [deliver,bySize,ite_eq_left (len.mpr (allowed.mp good))]
    simp [hidden,good]
  have no := mt (fun h ↦ allowed.mpr (len.mp h)) good
  simp [deliver,bySize,hidden,good,no]

theorem bySize_eq (j : Nat) (st : Backend (User m) Ω P)
    (v t : Observe.State (User m)) (ok : Observe.Fits E ω.1 st.1.1 v v.log) (eq : Match t v)
    (r : Request (User m)) (next : Response (User m) P n →
      Strategy (User m) (Response (User m) P n)) {g : DAG}
    (log : let G := (E.derived f).game
           let a := Strategy.ask r next
           Roster.Aligned (E.sample (G.finish k ω w j st a).1.1) g
             (v.log ++ (G.execute k ω w j st a).log)) :
    let y := ((E.derived f).game.call k ω st r (resulting r (w j))).reply
    deliver fill (allow k i) t r y = bySize fill (i.val+1) v r y := by
  cases r with
  | compromise x =>
    let z := E.snapshot st.1.1 k x
    let a := next (.inl (.snapshot z))
    let back := ((E.derived f).game.execute k ω w j st a).log
    have cap := Archive.captured ok.sourced (progress E f k ω w j st a) x k
    have full : Roster.Aligned (E.sample ((E.derived f).game.finish k ω w j st a).1.1) g
        ((v.log ++ [.compromise x z.seen]) ++ back) := by
      rw [List.append_assoc,List.singleton_append]
      exact log
    have age : Stable z.seen back := stable E f k ω w st j a x
    have see : view t x = z.seen := by
      rw [view,eq.shadow]
      exact seen E f k ω st v ok x
    exact decision fill k E i eq full cap age see
  | _ => rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys
