module

public import Proofs.BeeKEM.Security.SelectLevelsConeLight

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace History

open Attention Concentration
open Replay.Mixed (Seed encode)

abbrev Label (m : Nat → Nat) (σ : Nat → Type) :=
  ∀ z, Nat → Transcript (User (m z)) → σ z

structure Catalog (σ : Nat → Type) where
  items : ∀ z, Nat → Finset (σ z)
  width : Nat → Nat
  poly : PolyBound width
  size : ∀ z k, (items z k).card ≤ width z

def listed (f : Label m σ) (C : Catalog σ) : PublicEvent m :=
  fun z k t ↦ f z k t ∈ C.items z k

def common (W : Law m) (f : Label m σ) (b : Nat) : PublicEvent m :=
  fun z k t ↦ Heavy (W z k) (f z k) (z^b) (f z k t)

def omitted (p r : PublicEvent m) : PublicEvent m := fun z k t ↦ p z k t ∧ ¬ r z k t

def Typical (q : Nat → Nat) (W : Law m) (p : PublicEvent m) (f : Label m σ) :=
  ∀ a, ∃ C : Catalog σ, Accuracy a (mass q W (omitted p (listed f C)))

def FrequentValues (q : Nat → Nat) (W : Law m) (p : PublicEvent m) (f : Label m σ) :=
  ∀ a, ∃ b : Nat, Accuracy a (mass q W (omitted p (common W f b)))

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}
    {f : Label m σ} {C : Catalog σ} {a b : Nat}

theorem catalog_of_heavy (W : Law m) (f : Label m σ) (b : Nat) :
    ∃ C : Catalog σ, C.width = (fun z ↦ 2*z^b) ∧ listed f C = common W f b := by
  choose S size mem using fun z k ↦ heavy_set (W z k) (f z k) (z^b)
  have poly : PolyBound (fun z ↦ 2*z^b) := (PolyBound.const 2).mul
    (show PolyBound (fun z ↦ z^b) from ⟨b,0,fun _ _ ↦ le_rfl⟩)
  exact ⟨⟨S,_,poly,size⟩,rfl,funext fun z ↦ funext fun k ↦ funext fun t ↦
    propext (mem z k (f z k t))⟩

theorem FrequentValues.typical (ok : FrequentValues q W p f) : Typical q W p f := by
  intro a
  obtain ⟨b,yes⟩ := ok a
  obtain ⟨C,_,eq⟩ := catalog_of_heavy W f b
  exact ⟨C,by rwa [eq]⟩

end History

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
