module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFeatureGate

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

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

open Varying (height poly_height)
open Registration

namespace Codebook

variable (G : Codebook m q N) (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (d : Target.Selectors m q)

def check (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q)
    (f : ∀ z, Encoder.Limit (N z)) (G : Codebook m q N) : Spot.Test m q where
  run z k t := Cost.someOf (List.finRange (G.size z)) fun w ↦
    (G.code z k w).gate (Varying.positive q z) k (d z).2.2.1 (f z) t
  cheap := by
    obtain ⟨v,pv,fee⟩ := G.fee
    refine ⟨_,Cost.scan_poly G.width (Encoder.gate_poly pm pq G.poly (poly_height pq) pv),?_⟩
    intro z k pos t len views
    exact Cost.someOf_steps List.length_finRange.le fun w _ ↦
      Encoder.gate_steps _ _ _ _ _ _ (fee z k pos w) len views

variable {z k : Nat} {t : Transcript (User (m z))}

def compatible : PublicEvent m := fun z k t ↦
  ∃ w, (G.code z k w).consistent (Varying.positive q z) k (d z).2.2.1 t

def light (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  let hh := Varying.positive q z
  ∃ w, (G.code z k w).consistent hh k i t ∧ (G.code z k w).cost hh k i t ≤ L z

theorem light_compatible (yes : G.light d L z k t) : G.compatible d z k t :=
  let ⟨w,ok,_⟩ := yes
  ⟨w,ok⟩

variable (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : Screen.Accept k (d z).2.2.1.val t)
include run hit

theorem full (yes : G.compatible d z k t) :
    Cuts.Full (Varying.positive q z) k (d z).2.2.1 t :=
  let ⟨w,ok⟩ := yes
  (G.code z k w).full _ _ _ _ run hit ok

theorem compatible_iff :
    ((G.check pm pq d (fun _ _ _ ↦ true)).run z k t).value = true ↔ G.compatible d z k t := by
  simp only [check,Cost.someOf_true,List.mem_finRange,true_and,
    Encoder.gate_iff _ _ _ _ _ _ run hit,Encoder.allowed,and_true,compatible]

theorem light_iff (L : Nat → Nat) :
    ((G.check pm pq d (fun z ↦ Encoder.under (N z) (L z))).run z k t).value = true ↔
      G.light d L z k t := by
  simp only [check,Cost.someOf_true,List.mem_finRange,true_and,
    Encoder.gate_iff _ _ _ _ _ _ run hit,Encoder.under_iff,light]

end Codebook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
