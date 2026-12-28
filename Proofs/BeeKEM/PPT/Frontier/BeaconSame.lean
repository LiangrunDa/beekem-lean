module

public import Proofs.BeeKEM.PPT.Frontier.BeaconBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Beacon

variable {U : Type} {P : Suite} {n : Nat}

variable {I J : Public.Inputs U P}

def Answers (I : Public.Inputs U P) (f : U → P.SK) : Prop :=
  ∀ u l, (∀ p ∈ l, p = I.initial u) → I.compromise u l = l.map fun p ↦ (p,f u)

theorem same_step [DecidableEq U] (hi : I.initial = J.initial)
    (k : Nat) (s : Public.State U P) (r : Request U) (ok : Before.plain s.1 r = true)
    (equal : ∀ u, r = .compromise u →
      I.compromise u (I.retained s.1 k u) = J.compromise u (J.retained s.1 k u)) :
    I.plain k s r = J.plain k s r := by
  apply I.plain_eq
  cases r with
  | compromise u => exact equal u rfl
  | create u xs =>
    cases s.1 <;> cases xs <;> first | trivial | exact congrFun hi _
  | add u x =>
    cases s.1
    · trivial
    · exact fun _ ↦ congrFun hi _
  | update u =>
    cases hs : s.1 with
    | none => trivial
    | some g =>
      rw [hs,Before.plain] at ok
      exact fun h ↦ False.elim (by simp [h] at ok)
  | _ => cases s.1 <;> trivial

theorem visited {t t' : Transcript U} (eq : Before.early t = Before.early t') (u : U) :
    Visited t u ↔ Visited t' u := by rw [Visited,Visited,eq]

end Beacon

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
