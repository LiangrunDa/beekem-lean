module

public import Proofs.BeeKEM.Security.PhaseLearningPruneSupported
public import Proofs.BeeKEM.Security.PhaseLearningManyExactFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Keyed (Policy)
open HeldOut (Trace)
open Joint (Pair combine screen)

variable {P : Suite} {m q k B W n w t h : Nat}

variable {F : Feature m q W} {pool : Set (Trace m)} {r : Nat}
    {D : Online m q B} {i : Fin B} {x : Trace m} {α : Type}
    {v : α → Trace m} {c : α → Fin B}

namespace Exact

theorem ready (ok : Feasible F k (r+2) pool)
    {u : Nat} (pos : 0 < u) (bound : t*2 ≤ u^(r+1)) :
    Ready (Many.Exact.plan (rule F) r u pos) k t {v | Joint.Eligible k pool v} := by
  intro v inside
  let Z := combine k v
  have inc (a) : Z a ∈ Greedy.allowed pool := Greedy.screened (inside _ _)
  obtain ⟨d,good⟩ := (ok.allowed (by omega)).pairs inc
  apply wallet_iff.mpr
  exact Many.Exact.proper (edge := fun a b ↦ edge F k (Z a) (Z b)) pos bound
    (fun _ _ ↦ symm ..) ⟨d,wallet_iff.mp good⟩

variable {bits m q N W : Nat → Nat}

def plans (F : Fields bits m q N W) (r d : Nat) :
    Plans bits m q N (Many.Exact.groups m q W r d) W :=
  Many.Exact.plans (Many.Meter.rules (fun _ ↦ rule) F) r d

open Phase.Auto (Cuts)
open Residual (Amount)
variable {P : Nat → Suite} [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {h : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {J : Cuts q N}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {F : Fields bits m q N W} {err : Amount}

theorem attains (ok : Supported J hh K e S f A F (fun _ ↦ r+2) err) (d : Nat) :
    Attains J hh K e S f A (plans F r d) d err := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z k hk
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,task,rare⟩ := each u
  exact ⟨_,ready task (Many.limit_pos m q W (r+1) d z) (Many.Exact.enough m q W r d z),rare⟩

end Exact

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
