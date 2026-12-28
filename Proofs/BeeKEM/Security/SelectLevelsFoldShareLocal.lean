module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShareDominant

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

namespace Share

open Concentration Finset
open Attention (Law mass)
open Policies.Reach (Solo Entry Pool budget budget_poly)

def Local (W : Law m) (q : Nat → Nat) :=
  ∀ a : Nat, ∃ b l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
    Frequent (weighted W q z k) (eligible m q z k) (fun e : Pool m q b z ↦ pays z k e.val)
      (z^a) (z^b)

def Detectable (W : Law m) (q : Nat → Nat) :=
  ∀ p : Event m q, Diffuse W p → UniformSmall (mass q W (anyAt p))

def Directories (W : Law m) (q : Nat → Nat) :=
  ∀ a, ∃ B : Policies.Rules m q, Accuracy a (mass q W (Many.someSlot (uncovered B)))

variable {W : Law m}

theorem Local.directories (ok : Local W q) (pq : PolyBound q) : Directories W q := by
  intro a
  obtain ⟨r,n,power⟩ := pq.add (PolyBound.const 1)
  obtain ⟨b,l,step⟩ := ok (a+r)
  obtain ⟨B,_,_,thin⟩ := thinning W pq b
  have below : Accuracy (a+r) (rate W (missedBy B)) := by
    refine ⟨l,fun z hz k pos ↦ ?_⟩
    let j := clipped q z k
    rw [← Nat.cast_pow]
    apply le_of_not_gt
    intro big
    obtain ⟨c,more⟩ := step z hz j (clipped_pos q z pos) (clipped_le q z k)
      (missedBy B z j) (fun _ h ↦ h.1) big
    rw [Nat.cast_pow] at more
    exact more.not_ge (thin z j c)
  refine ⟨B,?_⟩
  rw [← any_missed]
  exact (below.scale power).mono fun z k _ ↦ mass_le W _ z k

theorem Directories.detectable (all : Directories W q) (pq : PolyBound q) :
    Detectable W q := by
  intro p thin
  apply (rate_iff _ _ pq).mp
  apply UniformSmall.by_approximation
  intro a
  obtain ⟨B,few⟩ := all a
  rw [← any_missed] at few
  refine ⟨_,_,few.mono (fun z k _ ↦ rate_le W _ z k),thin.covered pq B,fun z k _ ↦ ?_⟩
  let j := clipped q z k
  let f := fun x ↦ ∃ i, pays z j (entry B z j i) x
  rw [rate,(weighted W q z j).split (p z j) f,add_comm]
  exact add_le_add ((weighted W q z j).mono fun t h ↦ ⟨thin.1 z j t h.1,h.2⟩) le_rfl

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
