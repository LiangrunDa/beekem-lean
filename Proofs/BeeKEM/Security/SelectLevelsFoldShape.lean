module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOn

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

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

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

namespace Static

open Policies.Reach (Solo)
open Share.Paid (constant)
open Folded

namespace Shape

open Native
open Cuts (Full price)

abbrev Counts (m q : Nat) := ((Fin (m+2) × Fin (m+2)) × Fin (q+2)) × Fin (q+2)

def encode (m q : Nat) : Counts m q ≃ Fin (Cuts.boardFee m q) :=
  (Equiv.prodCongr ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)
    (Equiv.refl _)).trans finProdFinEquiv

def tuple {m q : Nat} (D : Cuts.Data m q) : Counts m q :=
  (((Cuts.index D.x,Cuts.index D.y),Cuts.index D.u),Cuts.index D.v)

def bill {m q : Nat} (x : Counts m q) : Nat :=
  let (((a,b),c),d) := x
  (a.val+b.val).choose a.val * (c.val+d.val).choose c.val

theorem bill_eq {m q h : Nat} (p : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    bill (tuple (Cuts.data p k i t)) = price p k i t := rfl

abbrev Profile (m q : Nat → Nat) := ∀ z, Counts (m z) (q z)
abbrev Curve (m q : Nat → Nat) := ∀ z, Option (Counts (m z) (q z))

def always (x : Profile m q) : Curve m q := fun z ↦ some (x z)

def select (J : Curve m q) : CountTests.Boards m q := fun z _ _ a b c d ↦
  decide (some (((a,b),c),d) = J z)

def exactly (pm : PolyBound m) (pq : PolyBound q) (J : Curve m q) :=
  CountTests.condition pm pq (select J)

def witness (J : Curve m q) : Many.Test m q := fun z k i t ↦
  let p := Varying.positive q z
  Native.present (height q z) i t ∧ Full p k i t ∧ some (tuple (Cuts.data p k i t)) = J z

variable (pm : PolyBound m) (pq : PolyBound q)

theorem relative (J : Curve m q) :
    Transfer.Relative (prices pm pq (fun _ ↦ 0)) (exactly pm pq J) (witness J) := by
  intro z k _ _ t _ hit bad
  rw [prices,CountTests.excluded] at bad
  obtain ⟨i,ok,pres,_⟩ := bad
  have yes := hit i ok.2 pres
  exact ⟨i,ok,pres,yes.1,of_decide_eq_true yes.2⟩

theorem under {x : Profile m q} (low : bill (x z) ≤ L z)
    {t : Transcript (User (m z))} (hit : ((exactly pm pq (always x)).rule z k).holds t) :
    ((prices pm pq L).rule z k).holds t := by
  intro i ask pres
  have yes := hit i ask pres
  have eq : some (tuple (Cuts.data (Varying.positive q z) k i t)) = some (x z) :=
    of_decide_eq_true yes.2
  apply CountTests.passing.mpr
  refine ⟨yes.1,.inr ?_⟩
  rw [← bill_eq,Option.some.inj eq]
  exact low

theorem same {J K : Curve m q} (eq : J z = K z)
    {t : Transcript (User (m z))} (hit : ((exactly pm pq J).rule z k).holds t) :
    ((exactly pm pq K).rule z k).holds t := by
  intro i ask pres
  have yes := hit i ask pres
  refine ⟨yes.1,decide_eq_true ?_⟩
  rw [← eq]
  exact of_decide_eq_true yes.2

end Shape

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
