module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShareThin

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

variable {W : Law m} {p : Event m q}

def covered (p : Event m q) (B : Policies.Rules m q) : Event m q := fun z k x ↦
  p z k x ∧ ∃ a, pays z k (entry B z k a) x

theorem dominant (W : Law m) (p : Event m q)
    (pq : PolyBound q) (B : Policies.Rules m q) :
    ∃ c : Solo m q, ∀ z k, rate W (covered p B) z k ≤
      (B.size z : ℝ≥0∞) * rate W (caught p c) z k := by
  choose j best using fun z k ↦ (weighted W q z k).best (p z k) (fun i ↦ pays z k (Reach.lookup B z k i))
  let c := Reach.extract B pq j
  refine ⟨c,fun z k ↦ ?_⟩
  let a := clipped q z k
  let s := fun i : Fin (B.size z) ↦ pays z a (Reach.lookup B z a (some i))
  have bound := (weighted W q z a).directory_le s (covered p B z a) (fun i ↦ i)
    (e := rate W (caught p c) z k) (fun i ↦
      ((weighted W q z a).mono (fun _ h ↦ ⟨h.1.1,h.2⟩)).trans (best z a (some i)))
  have no : miss (covered p B z a) s (fun i ↦ i) = (fun _ ↦ False) := by
    funext t
    apply propext
    refine iff_false_intro fun lost ↦ ?_
    obtain ⟨i,hit⟩ := lost.1.2
    exact lost.2 i hit
  rw [no,(weighted W q z a).empty,zero_add] at bound
  exact bound

theorem Diffuse.covered (ok : Diffuse W p) (pq : PolyBound q) (B : Policies.Rules m q) :
    UniformSmall (rate W (covered p B)) := by
  obtain ⟨c,hi⟩ := dominant W p pq B
  exact ((ok.2 c).mul_poly B.poly).mono fun z k _ ↦ hi z k

theorem Diffuse.any_covered (ok : Diffuse W p) (pq : PolyBound q) (B : Policies.Rules m q) :
    UniformSmall (mass q W (anyAt (Share.covered p B))) :=
  (rate_iff _ _ pq).mp (ok.covered pq B)

theorem diffuse_iff (pq : PolyBound q) :
    Diffuse W p ↔ (∀ z k x, p z k x → eligible m q z k x) ∧
      ∀ B : Policies.Rules m q, UniformSmall (mass q W (anyAt (Share.covered p B))) := by
  refine ⟨fun h ↦ ⟨h.1,h.any_covered pq⟩,fun h ↦ ⟨h.1,fun c ↦ ?_⟩⟩
  refine ((rate_iff _ _ pq).mpr (h.2 c.menu)).mono fun z k _ ↦ ?_
  exact (weighted W q z _).mono fun _ yes ↦ ⟨yes.1,(0 : Fin 1),yes.2⟩

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
