module

public import Proofs.BeeKEM.PPT.Frontier.PilotBase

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

open Training (blank)
open Adaptive (bridge)

def runner (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (pad : Bits n)
    (x : Draw P m q h) : Levels.Online.Driver P n m where
  input := Select.expose fill (Select.book (blank m q).leaves x)
    (Plain.clip q h (Levels.stage (blank m q) hh fill x 0))
  test := Levels.check (blank m q) (Wide.table x)
  has := Select.known (Select.book (blank m q).leaves x)
  output := Plain.read hh pad (Select.raw g x)

theorem first_run (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (x : Draw P m q h)
    (cut : Nat) (coins : Nat → Bits n) :
    let D := runner hh g fill pad x
    (Levels.firstTree (blank m q) hh g fill k A pad x).eval (ReadTree.cut cut coins) =
      D.run k cut coins (none,∅) (A (Derived.tags x) (.inl (.ready D.input.initial))) := by
  intro D
  exact (D.run_value k cut coins (none,∅)
    (A (Derived.tags x) (.inl (.ready D.input.initial))) 0 id).symm

section

variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (pad : Bits n)
    (ids : Wide.Slot q → P.PK) (pk : User m → P.PK) (sk sk' : User m → P.SK)
    (x : Draw P m q h)

local notation "D" => runner hh g fill pad (graft ids pk sk x)
local notation "E" => runner hh g fill pad (graft ids pk sk' x)

theorem same_has : (D).has = (E).has := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [runner, Select.known_iff,public_eq ids pk sk sk' x]

theorem same_stage :
    Levels.stage (blank m q) hh fill (graft ids pk sk x) 0 =
      Levels.stage (blank m q) hh fill (graft ids pk sk' x) 0 := by
  rw [Levels.stage,Levels.stage,public_eq ids pk sk sk' x]
  let tab := Wide.table (graft ids pk sk' x)
  let rows := Levels.rest (blank m q) fill 0 tab (graft ids pk sk' x)
  have projected (j : Wide.Slot q) (l : Fin h) (v : Version P) :
      Levels.projectBox (blank m q) hh j tab (graft ids pk sk x) l v =
        Levels.projectBox (blank m q) hh j tab (graft ids pk sk' x) l v := by
    funext p
    rw [Levels.projectBox,Levels.projectBox,
      ite_eq_right (by simp [blank]),ite_eq_right (by simp [blank])]
  have packets (j : Wide.Slot q) (u : User m) (t : Tree (User m) P) :
      Levels.packet (blank m q) hh tab (graft ids pk sk x) j (rows j) u t =
        Levels.packet (blank m q) hh tab (graft ids pk sk' x) j (rows j) u t := by
    simp only [Levels.packet,Levels.project,projected]
  exact congrArg (fun f ↦ Public.Inputs.mk (P := P) (U := User m) (fun u ↦ tab (Wide.init u)) f (fun _ _ ↦ []))
    (funext fun u ↦ funext fun op ↦ funext fun t ↦ packets (Repeated.slot q op) u t)

theorem common :
    Levels.Online.Driver.Match (q+2) D (bridge D E) := by
  have st := same_stage hh fill ids pk sk sk' x
  have tab := public_eq ids pk sk sk' x
  have out : Select.raw g (graft ids pk sk x) = Select.raw g (graft ids pk sk' x) := by
    funext j l
    rfl
  refine ⟨?_,rfl,rfl,?_,?_,?_⟩
  · have first := congrArg (fun I ↦ (Plain.clip q h I).initial) st
    exact first
  · intro op _ _ u t
    exact congrArg (fun I ↦ (Plain.clip q h I).patch u op t) st
  · intro op _ _
    exact congrArg (fun v ↦ Levels.check (blank m q) v op) tab
  · intro p _
    exact congrArg (fun a ↦ Plain.read hh pad a p) out

end

end Pilot

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
