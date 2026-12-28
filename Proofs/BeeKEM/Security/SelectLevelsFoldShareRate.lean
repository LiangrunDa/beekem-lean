module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRequestGoal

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

abbrev Point (m q : Nat) := Slot q × Transcript (User m)

abbrev Event (m q : Nat → Nat) := ∀ z, Nat → Point (m z) (q z) → Prop

def tag {n u : Nat} (W : Weights (Transcript (User n))) (p : Slot u) : Weights (Point n u) where
  value f := W.value fun t ↦ f (p,t)
  empty := W.empty
  bound _ := W.bound _
  mono ok := W.mono (fun t ↦ ok (p,t))
  split _ _ := W.split _ _

noncomputable def weighted (W : Law m) (q : Nat → Nat) (z k : Nat) :
    Weights (Point (m z) (q z)) :=
  Many.blend (Nat.succ_pos (q z)) (tag (W z k))

noncomputable def rate (W : Law m) (u : Event m q) (z k : Nat) :=
  (weighted W q z (clipped q z k)).value (u z (clipped q z k))

def anyAt (u : Event m q) : PublicEvent m := fun z k t ↦ ∃ p, u z k (p,t)

variable (W : Law m) (u : Event m q)

theorem rate_le (z k : Nat) : rate W u z k ≤ mass q W (anyAt u) z k := by
  let j := clipped q z k
  let f := fun p : Slot (q z) ↦ (W z j).value fun t ↦ u z j (p,t)
  change (∑ p, f p) / (↑(q z+1) : ℝ≥0∞) ≤ (W z j).value (anyAt u z j)
  rw [ENNReal.div_le_iff (by positivity) (ENNReal.natCast_ne_top _)]
  refine (sum_le_sum fun p _ ↦ (W z j).mono (p := fun t ↦ u z j (p,t))
    (r := anyAt u z j) fun _ h ↦ ⟨p,h⟩).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem mass_le (z k : Nat) : mass q W (anyAt u) z k ≤ (q z+1 : Nat) * rate W u z k := by
  let j := clipped q z k
  let f := fun p : Slot (q z) ↦ (W z j).value fun t ↦ u z j (p,t)
  change (W z j).value (anyAt u z j) ≤ (↑(q z+1) : ℝ≥0∞) * ((∑ p, f p) / ↑(q z+1))
  rw [ENNReal.mul_div_cancel (by positivity) (ENNReal.natCast_ne_top _)]
  unfold anyAt
  simpa only [f,mem_univ,true_and] using
    (W z j).exists_le (fun p t ↦ u z j (p,t)) univ

theorem rate_iff (pq : PolyBound q) :
    UniformSmall (rate W u) ↔ UniformSmall (mass q W (anyAt u)) :=
  ⟨fun low ↦ (low.mul_poly (pq.add (PolyBound.const 1))).mono fun z k _ ↦ mass_le W u z k,
    fun low ↦ low.mono fun z k _ ↦ rate_le W u z k⟩

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
