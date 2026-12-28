module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysRun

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

open Veil (Cache)

def Checks (p : Rule U) (s : Observe.State U) : Strategy U (Response U P n) → Prop
  | .stop _ => True
  | .ask r next =>
    (∀ x, r = .compromise x → (p s x).value = true) ∧
      ∀ y, Checks p (Observe.step s r).value (next y)

def Complies (p : Rule U) (A : Player U P n) := ∀ y, Checks p Observe.start (A y)

theorem follows_rule (p : Rule U) (v : Observe.State U) (g : Cache U P)
    (a : Strategy U (Response U P n)) : Checks p v (route p v g a) := by
  induction a generalizing v g with
  | stop => trivial
  | ask r next ih =>
    rw [route,Checks]
    exact ⟨fun x go ↦ (authorized p v go).2,fun _ ↦ ih _ _ _⟩

theorem complies (p : Rule U) (A : Player U P n) :
    Complies p (run p A) := fun y ↦ follows_rule p Observe.start none (A y)

variable (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (i : Slot q)

theorem clear_tail (j : Nat) (st : Backend (User m) Ω P)
    (v : Observe.State (User m)) (a : Strategy (User m) (Response (User m) P n))
    (ok : Observe.Fits D ω.1 st.1.1 v v.log) (good : Checks (allow k i) v a) :
    let rest := ((D.derived f).game.execute k ω w j st a).log
    ∀ x s, Query.compromise x s ∈ rest →
      k ≤ rotations (v.log ++ rest) s x (i.val+1) := by
  induction a generalizing j st v with
  | stop => exact fun _ _ h ↦ nomatch h
  | ask r next ih =>
    rw [Checks] at good
    let y := (D.derived f).game.call k ω st r (resulting r (w j))
    let rest := ((D.derived f).game.execute k ω w (j+r.cost) y.state (next y.reply)).log
    change ∀ x s, Query.compromise x s ∈ r.record y :: rest →
      k ≤ rotations (v.log ++ r.record y :: rest) s x (i.val+1)
    intro x s mem
    rcases List.mem_cons.mp mem with now|later
    · cases r with
      | compromise u =>
        obtain ⟨rfl,rfl⟩ := Query.compromise.inj now
        have yes := (permit k i v x).mp (good.1 x rfl)
        rw [seen D f k ω st v ok x] at yes
        have reliable : Stable (st.1.1.inbox x) rest :=
          stable D f k ω w y.state _ (next y.reply) x
        rw [← List.singleton_append,← List.append_assoc]
        exact (reliable.count (v.log ++ [.compromise x (st.1.1.inbox x)]) x (i.val+1)).symm ▸ yes
      | _ => contradiction
    · have step := ok.step (st := st) f k r (w j)
      have fit : Observe.Fits D ω.1 y.state.1.1 (Observe.step v r).value
          (Observe.step v r).value.log :=
        ⟨step.sourced,step.original,step.shadow,rfl⟩
      have h := ih y.reply (j+r.cost) y.state _ fit (good.2 _) x s later
      rw [step.log,List.append_assoc,List.singleton_append] at h
      exact h

theorem clear {A : Player (User m) P n} (good : Complies (allow k i) A) :
    PrefixClock.Clear k (i.val+1) ((D.derived f).game.run A k w ω).log :=
  clear_tail D f k ω w i 0 ((D.derived f).game.init k ω).1 Observe.start
    (A ((D.derived f).game.init k ω).2) (Observe.fits_start D ω.1) (good _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys
