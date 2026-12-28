module

public import Proofs.BeeKEM.Security.PhasePrivateSingleRouteMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single.Target

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount magnitude)
open Oracle.RandomBits (clipped)
open Learning.BatchFit.Prune.Sampling (Setup)
open Window
open Window.Sampler.Bucket (half up down half_poly)

open Wide.Select.Common.Pack
open Agreement (Backend resulting)

abbrev ViewState (U : Type) := Public.State U Syntax.UnitSuite

variable {U Ω R : Type} {P : Suite} {n : Nat}

def forget (s : Public.State U P) : ViewState U := (Syntax.state s,s.2)

theorem erase_update (N : Network U P) (i : Nat) :
    (Syntax.skeleton N).isUpdate i = N.isUpdate i := by
  simp only [Network.isUpdate,Syntax.skeleton]
  cases N.msg i <;> rfl

variable [DecidableEq U]

theorem root (g : Public.Group U P) (u : U) (c : Nat) :
    ((Syntax.project g).root u c).isSome = (g.root u c).isSome := by
  have same : (Syntax.project g).index u c = g.index u c := rfl
  rw [Public.Group.root,Public.Group.root,same]
  cases g.index u c with
  | none => rfl
  | some i =>
    simp only [Option.bind_some,Syntax.project,erase_update]
    split <;> rfl

theorem read (s : Public.State U P) (u : U) (c : Nat) :
    (Public.read (forget s) u c).isSome = (Public.read s u c).isSome := by
  rcases s with ⟨v,past⟩
  by_cases used : (u,c) ∈ past
  · simp [Public.read,forget,used]
  simp only [Public.read,forget,used,↓reduceIte]
  cases v with
  | none => rfl
  | some g => exact root g u c

def advance (s : ViewState U) (r : Request U) : ViewState U :=
  ((Syntax.step s.1 r).state,match r with
    | .challenge u c | .reveal u c => (Public.fetch s u c).state.2
    | _ => s.2)

theorem next (I : Public.Inputs U P) (k : Nat) (s : Public.State U P) (r : Request U) :
    advance (forget s) r = forget (I.plain k s r).state := by
  apply Prod.ext
  · change (Syntax.step (Syntax.state s) r).state = _
    exact Syntax.next I k r s
  cases r with
  | challenge u c | reveal u c =>
    change (if (Public.read (forget s) u c).isSome then insert (u,c) s.2 else s.2) =
      (if (Public.read s u c).isSome then insert (u,c) s.2 else s.2)
    rw [read]
  | _ => rfl

def allow (s : ViewState U) : Request U → Bool
  | .challenge u c => (Public.read s u c).isSome
  | _ => true

theorem free (s : ViewState U) (r : Request U) (zero : r.cost = 0) : allow s r = true := by
  cases r <;> first | rfl | contradiction

theorem exact_read (D : Data U Ω P n) (s : Backend U Ω P) (src : D.Sourced s.1.1)
    (u : U) (c : Nat) :
    allow (forget (Live.project s.1)) (.challenge u c) =
      (D.controller.read s.1 u c).isSome := by
  rw [allow,read,← D.read_project s.1 src,Option.isSome_map]

theorem shadow (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (s : Backend U Ω P) (src : D.Sourced s.1.1)
    (seed : s.1.1.seed = ω.1) (r : Request U) (b : Bool) :
    advance (forget (Live.project s.1)) r =
      forget (Live.project ((D.derived f).game.call k ω s r (resulting r b)).state.1) := by
  rw [show (resulting r b) = (if r.cost = 0 then none else some b) from rfl,
    (D.derived_step f k ω s r b).1,← D.call_state k ω s r _ src seed,next]

end Proofs.BeeKEM.Security.Live.Phase.Private.Single.Target
