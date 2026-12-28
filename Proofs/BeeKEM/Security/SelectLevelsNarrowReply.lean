module

public import Proofs.BeeKEM.Security.SelectLevelsNarrowRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Narrow

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (c b k : Nat)

theorem recover (v : Observe.State U) (x : U) (s : Snapshot U P) (le : s.held.length ≤ k) :
    let z := {s with held := s.held.take (min b k)}
    let front := if z.held.length ≤ LateKeys.rotations v.log z.seen x c
      then z.held else Redact.cover fill 0 z.held
    Redact.restore fill k (s.held.map Prod.fst) front =
      Redact.cover fill (width c b v x s) s.held := by
  dsimp only
  have lens : (s.held.take (min b k)).length = min b s.held.length := by
    rw [List.length_take,min_assoc,min_eq_right le]
  rw [width,lens]
  split
  · rw [Redact.restored _ _ _ le,cover_min _ _ _ le]
  · exact restore_hidden _ _ _ le

variable (D : Data U Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n))

theorem one (v : Observe.State U) (d : Nat) (st : Backend U Ω P) (r : Request U) (a : Bool)
    (src : D.Sourced st.1.1) :
    let y := ((D.derived f).game.call k ω st r (resulting r a)).reply
    let short := Veil.trim (top U (min b k)) d r y
    Redact.rebuild fill k (.inl (.ready (D.initial st.1.1.seed))) st.1.1.project r
      (LateKeys.bySize fill c v r short) = deliver fill c b v r y := by
  cases r with
  | compromise x =>
    let y : Response U P n := .inl (.snapshot (D.snapshot st.1.1 k x))
    change Redact.rebuild fill k (.inl (.ready (D.initial st.1.1.seed))) st.1.1.project
      (.compromise x) (LateKeys.bySize fill c v (.compromise x)
        (Veil.trim (top U (min b k)) d (.compromise x) y)) =
      deliver fill c b v (.compromise x) y
    have eq := recover fill c b k v x _ (D.snapshot_bound st.1.1 k x)
    dsimp only at eq
    dsimp only [y,Veil.trim,top,LateKeys.bySize,deliver]
    split <;> rename_i cond
    · rw [ite_eq_left cond] at eq
      dsimp only [Redact.rebuild]
      rw [Redact.published _ _ _ _ src,eq]
    · rw [ite_eq_right cond] at eq
      dsimp only [Redact.deliver,Veil.quiet,Redact.rebuild]
      rw [Redact.published _ _ _ _ src,eq]
  | _ => rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Narrow
