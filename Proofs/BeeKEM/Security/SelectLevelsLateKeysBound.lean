module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysSecure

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

open Wide.Select.Common.Pack
open Family.Paths
variable {Y : Type} {c : Nat}

def Bound (c : Nat) (s : Syntax.State U) : Strategy U Y → Prop
  | .stop _ => True
  | .ask r next =>
    (∀ x j, r = .challenge x j → (Syntax.step s r).op ≤ c) ∧
      ∀ y, Bound c (Syntax.step s r).state (next y)

def Ceiling (c : Nat) (A : Game.Player U Y) := ∀ y, Bound c none (A y)

theorem Bound.paths {a b : Strategy U Y} {s : Syntax.State U}
    (r : From a b) (ok : Bound c s a) : Bound c s b := by
  induction r generalizing s with
  | stop => trivial
  | ask same pick _ ih =>
    rw [Bound] at ok ⊢
    rcases same with rfl|⟨x,j,rfl,rfl⟩
    · exact ⟨ok.1,fun y ↦ ih y (ok.2 _)⟩
    exact ⟨(fun _ _ h ↦ nomatch h),fun y ↦ ih y (ok.2 _)⟩

theorem Bound.actual (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (j : Nat) (st : Backend U Ω P)
    (v : Observe.State U) (a : Strategy U (Response U P n))
    (fit : Observe.Fits D ω.1 st.1.1 v v.log) (ok : Bound c v.s a) :
    let rest := ((D.derived f).game.execute k ω w j st a).log
    ∀ x d i, Query.challenge x d i ∈ rest → i ≤ c := by
  induction a generalizing st j v with
  | stop => exact fun _ _ _ h ↦ nomatch h
  | ask r next ih =>
    rw [Bound] at ok
    let y := (D.derived f).game.call k ω st r (resulting r (w j))
    have step := fit.step (st := st) f k r (w j)
    intro rest x d i mem
    have sent : r.record (Syntax.step v.s r) = r.record y := by
      have he := step.log
      rw [Observe.step_log] at he
      exact List.singleton_inj.mp (List.append_cancel_left he)
    rcases List.mem_cons.mp mem with now|tail
    · have ask : Query.challenge x d i = r.record (Syntax.step v.s r) := now.trans sent.symm
      cases r with
      | challenge =>
        obtain ⟨rfl,rfl,rfl⟩ := Query.challenge.inj ask
        exact ok.1 _ _ rfl
      | _ => contradiction
    exact ih y.reply (j+r.cost) y.state (Observe.step v r).value
      ⟨step.sourced,step.original,step.shadow,rfl⟩ (ok.2 _) x d i tail

theorem Ceiling.actual (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    {A : Player U P n} (ok : Ceiling c A) :
    ∀ x d i, Query.challenge x d i ∈ ((D.derived f).game.run A k w ω).log → i ≤ c :=
  Bound.actual D f k ω w 0 _ Observe.start (A ((D.derived f).game.init k ω).2)
    (Observe.fits_start D ω.1) (ok _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys
