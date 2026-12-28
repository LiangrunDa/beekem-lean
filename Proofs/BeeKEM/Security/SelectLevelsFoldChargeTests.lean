module

public import Proofs.BeeKEM.Security.SelectLevelsFoldChargeSlow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

namespace Sampling

open Varying (height poly_height)
open Registration
open Attention (Law mass mass_mono Compares)
open RunBook.Repair (expense)

namespace Escape

open Folded
open RunBook (price history)
open RunBook.Repair (wrong)
open LeafChoice (exposed)

variable {W : Law m} {d : Target.Selectors m q} {p v : PublicEvent m}
    {R : Nat → Nat} {z k : Nat} {t : Transcript (User (m z))}

variable (pm : PolyBound m) (pq : PolyBound q)
    (B : Nat → Rules m q) (D : Nat → Source m q)

def simple (d : Target.Selectors m q) (a j : Nat) : PublicEvent m := fun z k t ↦
  (RunMenu.rules pm pq a).covers d z k t ∨
  (EditMenu.lift pm pq (B j) a).covers d z k t ∨ rich (D j) d a (fun n ↦ n^a) z k t

def tests (d : Target.Selectors m q) (R : Nat → Nat) : PublicEvent m := fun z k t ↦
  any (simple pm pq B D d) (R z) z k t

theorem simple_small (yes : Scattered W d p) (a j : Nat) :
    UniformSmall (mass q W (intersection p (simple pm pq B D d a j))) := by
  have diff := scatter pq yes
  have first := diff.covered pq (RunMenu.rules pm pq a)
  have second := diff.covered pq (EditMenu.lift pm pq (B j) a)
  have third := yes.2 (D j) a (fun n ↦ n^a) ⟨a,0,fun _ _ ↦ le_rfl⟩
  refine (first.add (second.add third)).mono fun z k _ ↦ ?_
  let l := clipped q z k
  let one := Reach.covered d p (RunMenu.rules pm pq a) z l
  let two := Reach.covered d p (EditMenu.lift pm pq (B j) a) z l
  let three := intersection p (rich (D j) d a (fun n ↦ n^a)) z l
  refine le_trans ?_ (le_trans ((W z l).union_le one fun y ↦ two y ∨ three y)
    (add_le_add le_rfl ((W z l).union_le two three)))
  refine (W z l).mono ?_
  rintro y ⟨mem,h|h|h⟩
  · exact .inl ⟨mem,h⟩
  · exact .inr (.inl ⟨mem,h⟩)
  exact .inr (.inr ⟨mem,h⟩)

theorem thin (yes : Scattered W d p) :
    ∃ R, Growing R ∧ UniformSmall (mass q W (intersection p (tests pm pq B D d R))) :=
  simultaneous _ (simple_small pm pq B D yes)

end Escape

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
