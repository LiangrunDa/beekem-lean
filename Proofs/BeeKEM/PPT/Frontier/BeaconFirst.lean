module

public import Proofs.BeeKEM.PPT.Frontier.BeaconGuard
public import Proofs.BeeKEM.PPT.Frontier.BeaconLookup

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

variable {P : Suite} {m q h n : Nat} {x : Draw P m q h}

open Before (early)
open Training (blank)
variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (x : Draw P m q h)
    (p : ReadTree.Policy (Bits n))

local notation "D" => Pilot.runner hh g fill pad x

theorem first :
    Before.early ((Levels.firstTree (blank m q) hh g fill k A pad x).eval p) =
      Before.early (Before.play (D).output p (D).input k (none,∅) 0 (A (Derived.tags x) (.inl (.ready (Intake.initial x))))) := by
  unfold Levels.firstTree Levels.tree Public.Inputs.tree
  rw [Before.eval]
  apply guarded
  · exact Select.lists _ _ _
  · intro u
    exact Select.recognizes _ x ⟨Wide.init u,rfl,rfl⟩
  · trivial
  · exact fun _ h ↦ nomatch h

theorem answers_first (inj : Function.Injective (Intake.initial x)) :
    Answers (D).input (fun u ↦ (x.1 (Wide.init u)).2) := by
  intro u l held
  apply List.map_congr_left
  intro a mem
  rw [held a mem]
  exact congrArg (Prod.mk (Intake.initial x u)) (first_lookup fill x inj u)

theorem answers_real (K : Keys P) (e : P.SK ↪ Bits n) :
    Answers ((generate m q h hh K e).publicInputs x) (fun u ↦ K.sk (Intake.initial x u)) := by
  intro u l held
  apply List.map_congr_left
  intro a mem
  rw [held a mem]
  rfl

end Beacon

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
