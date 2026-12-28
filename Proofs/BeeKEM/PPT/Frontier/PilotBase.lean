module

public import Proofs.BeeKEM.PPT.Frontier.AfterFinal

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

namespace Pilot

variable {P : Suite} {n m q h : Nat}
    {ids : Wide.Slot q → P.PK} {pk : User m → P.PK} {sk sk' : User m → P.SK}
    {hh : 0 < h} {x : Draw P m q h}

def graft (ids : Wide.Slot q → P.PK) (pk : User m → P.PK) (sk : User m → P.SK)
    (x : Draw P m q h) : Draw P m q h :=
  (fun a ↦ Sum.elim (fun u ↦ (pk u,sk u)) (fun v ↦ x.1 (.inr v)) a,
    fun j ↦ ((ids j,(x.2 j).1.2),(x.2 j).2))

def implant (ids : Wide.Slot q → P.PK) (pk : User m → P.PK) (sk : User m → P.SK)
    (w : Plain.Reserve P n m q h) : Plain.Reserve P n m q h :=
  (((graft ids pk sk w.1.1.1,w.1.1.2),w.1.2),w.2)

@[simp] theorem tags : Derived.tags (graft ids pk sk x) = ids := rfl

@[simp] theorem initial : Intake.initial (graft ids pk sk x) = pk := rfl

theorem public_eq (ids : Wide.Slot q → P.PK) (pk : User m → P.PK) (sk sk' : User m → P.SK)
    (x : Draw P m q h) :
    Wide.table (graft ids pk sk x) = Wide.table (graft ids pk sk' x) := by
  funext a
  cases a <;> rfl

theorem outside_eq (u : User m) (eq : ∀ v, v ≠ u → sk v = sk' v)
    {a : Address m q h} (ne : a ≠ Wide.init u) :
    (graft ids pk sk x).1 a = (graft ids pk sk' x).1 a := by
  rcases a with v|v
  · exact congrArg (Prod.mk (pk v)) (eq v fun same ↦ ne (congrArg Sum.inl same))
  rfl

theorem graft_self (x : Draw P m q h) :
    graft (Derived.tags x) (Intake.initial x) (fun u ↦ (x.1 (Wide.init u)).2) x = x := by
  refine Prod.ext (funext fun a ↦ ?_) rfl
  cases a <;> rfl

theorem graft_graft (ids : Wide.Slot q → P.PK) (pk : User m → P.PK) (sk : User m → P.SK)
    (ids' : Wide.Slot q → P.PK) (pk' : User m → P.PK) (sk' : User m → P.SK)
    (x : Draw P m q h) :
    graft ids pk sk (graft ids' pk' sk' x) = graft ids pk sk x := by
  refine Prod.ext (funext fun a ↦ ?_) rfl
  cases a <;> rfl

end Pilot

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
