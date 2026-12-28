module

public import Proofs.BeeKEM.Security.SelectLevelsConeResolver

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
open Attention (eligible serves missed captured mass remaining sweep)
open Replay.Mixed (Seed encode)

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}
    {f : Label m σ} {C : Catalog σ} {a b : Nat}

def causal (d : Target.Selectors m q) : Label m (fun z ↦ Cone.Stamp (m z)) :=
  fun z _ t ↦ Cone.stamp ((d z).2.2.1.val+1) t

def decode (d : Target.Selectors m q) : Decoder (fun z ↦ Cone.Stamp (m z)) m q :=
  fun z _ s ↦ Cone.seed (Varying.positive q z) (d z).2.2.1 s

theorem resolves (d : Target.Selectors m q) : Resolves d (causal d) (decode d) :=
  fun _ _ _ yes ↦ Cone.serves yes rfl

theorem fixed (d : Target.Selectors m q) (C : Catalog (fun z ↦ Cone.Stamp (m z))) :
    Admission.Fixed d (listed (causal d) C) := (resolves d).fixed C

theorem common_causal (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q)
    (C : Catalog (fun z ↦ Cone.Stamp (m z))) :
    Admission.Common d (listed (causal d) C) := (resolves d).common C pm pq

def Recurrent (W : Law m) (d : Target.Selectors m q) :=
  FrequentValues q W (Attention.eligible d) (causal d)

theorem recurrent_iff : Recurrent W d ↔ Typical q W (Attention.eligible d) (causal d) :=
  typical_iff.symm

theorem Recurrent.detectable (ok : Recurrent W d) : Detectable W d :=
  (resolves d).detectable (recurrent_iff.mp ok)

theorem recurrent_of_catalog (W : Law m) (C : Catalog (fun z ↦ Cone.Stamp (m z)))
    (yes : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t, Attention.eligible d z k t →
      Cone.stamp ((d z).2.2.1.val+1) t ∈ C.items z k) :
    Recurrent W d :=
  recurrent_iff.mpr (typical_of_cover q W C yes)

theorem causal_focus (ok : FrequentValues q W (region d p) (causal d)) :
    Focus W d p := (resolves d).focus ok.typical

end History

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
