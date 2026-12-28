module

public import Proofs.BeeKEM.Security.SelectLevelsVeilQuiet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veil

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

def row (U : Type) (k d i : Nat) : Plan U :=
  fun t _ ↦ ⟨if t < d then k else if t = d then i else 0,5⟩

theorem row_paid {b i : Nat} (hk : k ≤ b) (hi : i ≤ b) :
    Paid (row U k d i) (b+5) := by
  intro t _
  dsimp only [row]
  split_ifs <;> omega

theorem shift (U : Type) (k d : Nat) : row U k d k = row U k (d+1) 0 := by
  funext t _
  simp only [row]
  split_ifs <;> first | rfl | omega

variable {p v : Plan U}

theorem trim_eq (eq : ∀ x, (p d x).value = (v d x).value) (r : Request U)
    (y : Response U P n) : trim p d r y = trim v d r y := by
  cases r with
  | compromise x =>
    rcases y with y|y
    · cases y <;> simp only [trim,eq]
    · rfl
  | _ => rfl

theorem cap_eq (a : Strategy U (Response U P n)) (eq : ∀ t ≥ d, ∀ x,
    (p t x).value = (v t x).value) : cap p d a = cap v d a := by
  induction a generalizing d with
  | stop => rfl
  | ask r next ih =>
    rw [cap,cap]
    congr 1
    funext y
    rw [trim_eq (eq d le_rfl)]
    exact ih _ (fun t ge ↦ eq t (Nat.le_of_succ_le ge))

theorem start (A : Player U P n) : limit (row U k 0 0) A = limit (quiet U) A :=
  funext fun _ ↦ cap_eq _ fun t _ _ ↦ by simp [row,quiet]

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n))

theorem reply (st : Backend U Ω P) (r : Request U) (b : Bool)
    (big : ∀ x, k ≤ (p d x).value) :
    let a := (D.derived f).game.call k ω st r (resulting r b)
    trim p d r a.reply = a.reply := by
  cases r with
  | compromise x =>
    change trim p d (.compromise x) (.inl (.snapshot (D.snapshot st.1.1 k x))) =
      .inl (.snapshot (D.snapshot st.1.1 k x))
    rw [trim,List.take_of_length_le ((D.snapshot_bound st.1.1 k x).trans (big x))]
  | _ => rfl

variable (w : Nat → Bool)

theorem original (st : Backend U Ω P) (j : Nat) {a : Strategy U (Response U P n)}
    (lim : a.Within q) (big : ∀ t, d ≤ t → t < d+q → ∀ x, k ≤ (p t x).value) :
    (D.derived f).game.execute k ω w j st (cap p d a) =
      (D.derived f).game.execute k ω w j st a := by
  induction a generalizing st j d q with
  | stop => rfl
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      rw [cap,Game.execute,Game.execute]
      dsimp only
      have eq := reply D f k ω st r (w j) (big d le_rfl (by omega))
      dsimp only [resulting] at eq
      rw [eq]
      rw [ih _ (d := d+1) _ _ (lim _) (fun t lo hi ↦ big t (by omega) (by omega))]

theorem finish {A : Player U P n} (lim : Game.QueryBound A q) :
    (D.derived f).game.run (limit (row U k q 0) A) k w ω = (D.derived f).game.run A k w ω :=
  original D f k ω w _ 0 (lim _) (fun t _ lt _ ↦ by simp only [row,Nat.zero_add] at *; simp [lt])

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veil
