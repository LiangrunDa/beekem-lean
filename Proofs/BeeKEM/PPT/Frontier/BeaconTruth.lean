module

public import Proofs.BeeKEM.PPT.Frontier.BeaconFirst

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

variable {P : Suite} {m q h n : Nat}

open Before (early)
open Training (blank)
variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (x : Draw P m q h)
    (p : ReadTree.Policy (Bits n))

theorem same_free {a b : Transcript (User m)} (eq : Before.early a = Before.early b) :
    free a = free b := by
  funext u
  rw [Bool.eq_iff_iff,free_iff,free_iff,Visited,Visited,eq]

theorem start {I J : Public.Inputs (User m) P} {f f' : User m → P.SK}
    (pk : User m → P.PK) (hi : I.initial = pk) (hj : J.initial = pk)
    (fi : Answers I f) (gj : Answers J f')
    (o o' : Public.Root (User m) P → Bits n) (p p' : ReadTree.Policy (Bits n))
    (k : Nat) (a : Strategy (User m) (Controller.Reply n (Live.Reply (User m) P)))
    (keep : ∀ u, Visited (Before.play o p I k (none,∅) 0 a) u → f u = f' u) :
    early (Before.play o p I k (none,∅) 0 a) = early (Before.play o' p' J k (none,∅) 0 a) :=
  sync (hi.trans hj.symm) fi gj o o' p p' k (none,∅) 0 a trivial (fun _ h ↦ nomatch h) keep

theorem stable (ids : Wide.Slot q → P.PK) (pk : User m → P.PK) (sk sk' : User m → P.SK)
    (u : User m) (inj : Function.Injective pk) (eq : ∀ v, v ≠ u → sk v = sk' v)
    (on : free ((Levels.firstTree (blank m q) hh g fill k A pad (Pilot.graft ids pk sk x)).eval p)
      u = true) :
    free ((Levels.firstTree (blank m q) hh g fill k A pad (Pilot.graft ids pk sk' x)).eval p) =
      free ((Levels.firstTree (blank m q) hh g fill k A pad (Pilot.graft ids pk sk x)).eval p) := by
  rw [free_iff,Visited,first] at on
  symm
  apply same_free
  rw [first,first]
  simp only [Pilot.initial,Pilot.tags] at on ⊢
  refine start (f := sk) (f' := sk') (I := (Pilot.runner hh g fill pad (Pilot.graft ids pk sk x)).input)
    (J := (Pilot.runner hh g fill pad (Pilot.graft ids pk sk' x)).input) pk rfl rfl
    (answers_first hh g fill pad (Pilot.graft ids pk sk x) inj)
    (answers_first hh g fill pad (Pilot.graft ids pk sk' x) inj)
    _ _ p p k (A ids (.inl (.ready pk))) ?_
  intro v mem
  apply eq v
  intro vu
  subst v
  exact on mem

theorem true_early (K : Keys P) (e : P.SK ↪ Bits n)
    (F : Transform (Draw P m q h) n) (y : Draw P m q h) (w : Nat → Bits n)
    (inj : Function.Injective (Intake.initial x)) :
    free ((Levels.firstTree (blank m q) hh g fill k A pad
      (Pilot.graft (Derived.tags x) (Intake.initial x) (fun u ↦ K.sk (Intake.initial x u)) y)).eval p)
      = free (Groups.transcript hh K e F k A x w) := by
  apply same_free
  rw [first,Groups.transcript,Live.Data.derived_tree,Public.Inputs.tree,Before.eval]
  let v := Pilot.graft (Derived.tags x) (Intake.initial x) (fun u ↦ K.sk (Intake.initial x u)) y
  simp only [Pilot.initial,Pilot.tags,id]
  refine start (I := (Pilot.runner hh g fill pad v).input)
    (J := (generate m q h hh K e).publicInputs x) (Intake.initial x) rfl rfl
    (answers_first hh g fill pad v inj) (answers_real hh x K e)
    _ _ p (Controller.schedule (fun _ ↦ false) w) k
    (A (Derived.tags x) (.inl (.ready (Intake.initial x)))) ?_
  exact fun _ _ ↦ rfl

end Beacon

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
