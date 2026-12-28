module

public import Proofs.BeeKEM.Security.SelectLevelsCollectScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open LateKeys (Bound)
open Wide.Select.Common.Pack

variable (fill : P.SK) (c k : Nat)

theorem cap_bound {a : Strategy U (Response U P n)} {s : Syntax.State U}
    (ok : Bound c s a) (d : Nat) : Bound c s (Veil.cap (Narrow.top U k) d a) := by
  induction a generalizing d s with
  | stop => trivial
  | ask r next ih =>
    rw [Bound] at ok
    rw [Veil.cap,Bound]
    exact ⟨ok.1,fun _ ↦ ih _ (ok.2 _) _⟩

def cut (A : Veil.Player U P n) :=
  Redact.overlay fill k (Veil.limit (Narrow.top U k)
    (collect fill c (EndFilter.wrap (Veil.test k) A)))

theorem cut_bound {A : Veil.Player U P n} (ok : LateKeys.Ceiling c A) :
    LateKeys.Ceiling c (cut fill c k A) :=
  fun y ↦ (cap_bound c k (bounded fill c ((ok y).gate (Veil.test k) Observe.start) []) 0).extend
    fill k y none

variable (D : Data U Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem full (st : Backend U Ω P) (v : Observe.State U) (d : Nat) (r : Request U) (b : Bool) :
    let y := ((D.derived f).game.call k ω st r (resulting r b)).reply
    let z := Narrow.deliver fill c 1 v r y
    Veil.trim (Narrow.top U k) d r z = z := by
  cases r with
  | compromise x =>
    let z := D.snapshot st.1.1 k x
    let t : Response U P n := .inl (.snapshot z)
    change Veil.trim (Narrow.top U k) d (.compromise x)
      (Narrow.deliver fill c 1 v (.compromise x) t) = _
    dsimp only [t,Narrow.deliver,Veil.trim,Narrow.top]
    rw [List.take_of_length_le ((Redact.size _ _ _).trans_le (D.snapshot_bound st.1.1 k x))]
    rfl
  | _ => rfl

theorem capped (j : Nat) (st : Backend U Ω P) (v : Observe.State U) (d : Nat)
    (a : Strategy U (Response U P n)) :
    let G := (D.derived f).game
    G.execute k ω w j st (Narrow.adapt fill c 1 v (Veil.cap (Narrow.top U k) d a)) =
      G.execute k ω w j st (Narrow.adapt fill c 1 v a) := by
  induction a generalizing j st v d with
  | stop => rfl
  | ask r next ih =>
    have eq := full fill c k D f ω st v d r (w j)
    dsimp only [resulting] at eq
    dsimp only [Narrow.adapt,Veil.cap,Game.execute]
    rw [eq,ih]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect
