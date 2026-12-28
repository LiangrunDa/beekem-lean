module

public import Proofs.BeeKEM.Security.SelectLevelsInstantTips

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Advance

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {U R : Type} {k d : Nat}

def charge : Request U → Nat
  | .add .. | .remove .. | .update .. => 1
  | _ => 0

def Within (q : Nat) : Strategy U R → Prop
  | .stop _ => True
  | .ask r next => charge r ≤ q ∧ ∀ y, Within (q - charge r) (next y)

def Limit (A : Game.Player U R) (q : Nat) := ∀ y, Within q (A y)

theorem of_within {a : Strategy U R} (bound : a.Within d) (le : d ≤ q) :
    Within q a := by
  induction a generalizing q d with
  | stop => trivial
  | ask r next ih =>
    have h : charge r ≤ 1 := by cases r <;> simp [charge]
    cases d with
    | zero => contradiction
    | succ => exact ⟨by omega,fun y ↦ ih y (bound y) (by omega)⟩

theorem of_queries {A : Game.Player U R} (bound : Game.QueryBound A q) : Limit A q :=
  fun y ↦ of_within (bound y) le_rfl

open Live.Public

variable [DecidableEq U] {I : Inputs U P} {s : Public.State U P}
    {roots : Root U P → Prop} {give : U → P.PK → Prop} {r : Request U}

theorem growth (I : Inputs U P) (k : Nat) (s : Public.State U P) (r : Request U) :
    boundary (I.plain k s r).state.1 ≤ boundary s.1 + charge r := by
  cases r with
  | add | remove | update => exact I.plain_growth k s _
  | challenge | reveal => exact le_rfl
  | deliver x c y =>
    change boundary (I.process k s.1 (.deliver x c y)).state ≤ boundary s.1
    cases s.1 with
    | none => exact le_rfl
    | some g => exact (g.deliver_rank x c y).le
  | compromise x =>
    change boundary (I.process k s.1 (.compromise x)).state ≤ boundary s.1
    cases s.1 <;> exact le_rfl
  | create x xs =>
    change boundary (I.process k s.1 (.create x xs)).state ≤ boundary s.1
    cases s.1 <;> cases xs <;> exact le_rfl

theorem follows {a : Strategy U (Controller.Reply n (Reply U P))}
    (many : I.FollowsOpen k roots give s a) {remaining : Nat}
    (limit : Within remaining a) (room : boundary s.1 + remaining ≤ q + 1) :
    I.FollowsOpen k (fun p ↦ roots p ∧ p.op ≤ q) give s a := by
  induction a generalizing s remaining with
  | stop => trivial
  | ask r next ih =>
    rw [Within] at limit
    have lo := limit.1
    have step := growth I k s r
    refine ⟨?_,fun y ↦ ih y (many.2 y) (limit.2 y) (by omega)⟩
    have here := many.1
    cases r with
    | update =>
      simp only [charge] at lo
      exact here.bounded (by omega)
    | compromise => exact here
    | _ => simp only [Inputs.OpenAt,Admits]

theorem bounded {A : Game.Player U (Controller.Reply n (Reply U P))}
    (many : I.OpenMulti k A roots give) (queries : Limit A q) :
    I.OpenMulti k A (fun p ↦ roots p ∧ p.op ≤ q) give := by
  apply follows many (queries _)
  change 1 + q ≤ q + 1
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Advance
