module

public import Proofs.BeeKEM.Security.SelectLevelsRedactFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Redact

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Veil (row quiet)

variable (fill : P.SK)
variable {p v : Veil.Plan U}

theorem deliver_eq (eq : ∀ x, (p d x).value = (v d x).value) (r : Request U)
    (y : Response U P n) : deliver fill p d r y = deliver fill v d r y := by
  cases r with
  | compromise x =>
    rcases y with y|y
    · cases y <;> simp only [deliver,eq]
    · rfl
  | _ => rfl

theorem adapt_eq (a : Strategy U (Response U P n)) (eq : ∀ t ≥ d, ∀ x,
    (p t x).value = (v t x).value) : adapt fill p d a = adapt fill v d a := by
  induction a generalizing d with
  | stop => rfl
  | ask r next ih =>
    rw [adapt,adapt]
    congr 1
    funext y
    rw [deliver_eq fill (eq d le_rfl)]
    exact ih _ (fun t ge ↦ eq t (Nat.le_of_succ_le ge))

theorem start (A : Veil.Player U P n) : player fill (row U k 0 0) A = player fill (quiet U) A :=
  funext fun _ ↦ adapt_eq fill _ fun t _ _ ↦ by simp [row,quiet]

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n))

theorem reply (st : Backend U Ω P) (r : Request U) (b : Bool)
    (big : ∀ x, k ≤ (p d x).value) :
    let a := (D.derived f).game.call k ω st r (resulting r b)
    deliver fill p d r a.reply = a.reply := by
  cases r with
  | compromise x =>
    change deliver fill p d (.compromise x) (.inl (.snapshot (D.snapshot st.1.1 k x))) =
      .inl (.snapshot (D.snapshot st.1.1 k x))
    rw [deliver,finished _ _ _ ((D.snapshot_bound st.1.1 k x).trans (big x))]
  | _ => rfl

variable (w : Nat → Bool)

theorem original (st : Backend U Ω P) (j : Nat) {a : Strategy U (Response U P n)}
    (lim : a.Within q) (big : ∀ t, d ≤ t → t < d+q → ∀ x, k ≤ (p t x).value) :
    (D.derived f).game.execute k ω w j st (adapt fill p d a) =
      (D.derived f).game.execute k ω w j st a := by
  induction a generalizing st j d q with
  | stop => rfl
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      rw [adapt,Game.execute,Game.execute]
      dsimp only
      have eq := reply fill D f k ω st r (w j) (big d le_rfl (by omega))
      dsimp only [resulting] at eq
      rw [eq]
      rw [ih _ (d := d+1) _ _ (lim _) (fun t lo hi ↦ big t (by omega) (by omega))]

theorem finish {A : Veil.Player U P n} (lim : Game.QueryBound A q) :
    (D.derived f).game.run (player fill (row U k q 0) A) k w ω = (D.derived f).game.run A k w ω :=
  original fill D f k ω w _ 0 (lim _) (fun t _ lt _ ↦ by simp only [row,Nat.zero_add] at *; simp [lt])

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Redact
