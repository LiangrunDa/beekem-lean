module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRestrictReader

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

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

open ByRequest.Static
open Output (Sub)

namespace Typical

open Attention (Law mass)
variable {W : Law m} {a : Nat}

namespace Balance

variable {p : PublicEvent m}

namespace Coverage

open ByRequest (uncovered uncovered_iff)
open Survives.Position (slice)
open Phase (windowEntry_hit)

open ByRequest.Share (join combine)
open Folded
open Adaptive.Ordinal (Chart)

variable {B C : Policies.Rules m q}

namespace Intervals

open RunBook.Restriction (restrictPolicy restrictMask result through)

variable (pm : PolyBound m) (pq : PolyBound q)

def product (pm : PolyBound m) (pq : PolyBound q) (B C : Policies.Rules m q) : Policies.Rules m q where
  size z := B.size z * C.size z
  poly := B.poly.mul C.poly
  entry z k a :=
    let e : Fin (B.size z) × Fin (C.size z) := finProdFinEquiv.symm a
    restrictPolicy (B.entry z k e.1) (C.entry z k e.2)
  read z k a :=
    let e : Fin (B.size z) × Fin (C.size z) := finProdFinEquiv.symm a
    RunBook.Restriction.reader (B.read z k e.1) (C.read z k e.2)
  fee := by
    obtain ⟨u,pu,l⟩ := B.fee
    obtain ⟨v,pv,r⟩ := C.fee
    exact ⟨_,RunBook.Restriction.fee_poly pm pq pu pv,
      fun z k pos _ ↦ RunBook.Restriction.steps (l z k pos _) (r z k pos _)⟩

noncomputable def refineMenu (B : Policies.Rules m q) (d : Nat) :=
  product pm pq B (RunMenu.rules pm pq d)

def canRefine (B : Policies.Rules m q) (d z k : Nat) (i : Slot (q z))
    (t y : Transcript (User (m z))) :=
  ∃ a, let M := (B.entry z k a).atLog y
       Neighborhood.Sub (TracePlan.required (Varying.positive q z) i t).leaves M ∧
         RunBook.Restriction.price M (Varying.positive q z) k i t ≤ d

theorem pair (B : Policies.Rules m q) (d : Nat) {i : Slot (q z)}
    {t y : Transcript (User (m z))} (sim : Follows t y) :
    (∃ a, Covers (((refineMenu pm pq B d).entry z k a).atLog y) (Varying.positive q z) k i t) ↔
      ∃ a, ∃ C : RunBook.Word (m z) (q z) d,
        Covers (result ((B.entry z k a).atLog y) C t) (Varying.positive q z) k i t := by
  constructor
  · rintro ⟨j,yes⟩
    let a : Fin (B.size z) × Fin (RunMenu.width (m z) (q z) d) := finProdFinEquiv.symm j
    refine ⟨a.1,RunMenu.tables (m z) (q z) d a.2,?_⟩
    simp only [refineMenu,product,RunMenu.rules,RunBook.Restriction.atLog,chart_same _ sim] at yes
    exact yes
  rintro ⟨a,C,yes⟩
  obtain ⟨c,rfl⟩ := (RunMenu.tables (m z) (q z) d).surjective C
  refine ⟨finProdFinEquiv (a,c),?_⟩
  let policy := fun x : Fin (B.size z) × Fin (RunMenu.width (m z) (q z) d) ↦
    restrictPolicy (B.entry z k x.1) ((RunMenu.rules pm pq d).entry z k x.2)
  change Covers ((policy (finProdFinEquiv.symm (finProdFinEquiv (a,c)))).atLog y) _ k i t
  rw [Equiv.symm_apply_apply]
  simp only [policy,RunMenu.rules,RunBook.Restriction.atLog,chart_same _ sim]
  exact yes

theorem hits_iff (B : Policies.Rules m q) (d : Nat) {i : Slot (q z)}
    {t y : Transcript (User (m z))} (sim : Follows t y)
    (run : Replay.RealLog (q z) (Varying.positive q z) k t) (hit : Screen.Accept k i.val t) :
    (∃ a, Covers (((refineMenu pm pq B d).entry z k a).atLog y) (Varying.positive q z) k i t) ↔
      Cuts.Full (Varying.positive q z) k i t ∧ canRefine B d z k i t y := by
  rw [pair pm pq B d sim]
  simp only [canRefine,RunBook.Restriction.exact_price run hit]
  exact ⟨fun ⟨a,sub,full,low⟩ ↦ ⟨full,a,sub,low⟩,fun ⟨full,a,sub,low⟩ ↦ ⟨a,sub,full,low⟩⟩

end Intervals

end Coverage

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
