module

public import Proofs.BeeKEM.Security.PhaseCostPrunePeelProductMain
public import Proofs.BeeKEM.Security.PhaseLearningPrunePeelMixed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product.Mixed

open IdealSecret SingleChallenge
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Labeling (Limits Site Buckets)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

open Cost (Tick)
open Joint.Meter.Color (Lookup)
open Peel.Product.Meter (Weights Fast Catalog)
open Joint (limits)
open Batch.Path (Sources)
open MeasureTheory
open Residual (magnitude)

def width (d : Nat) := Nat.clog 2 (2*d+2)

variable {m q d p W : Nat} {F : Feature m q W} {D : Buckets m q d} {H : Fin d → Bool}

structure Program (F : Feature m q W) (D : Buckets m q d) (H : Fin d → Bool) where
  field : Feature.Program F
  base : Lookup D.base
  addr : Lookup D.bit
  read : Fin d → Tick Bool
  value : ∀ i, (read i).value = H i

variable (V : Program F D H)

structure Program.Within (p : Nat) : Prop where
  field : V.field.Within p
  base : V.base.Within p
  addr : V.addr.Within p
  read : ∀ i, (V.read i).steps ≤ p

def weights : Weights (odds H) (width d) where
  read i b :=
    let t := V.read i
    ⟨if t.value then 1 else if b then 1 else 2*d+1,t.steps+6⟩
  value i b := by
    simp only [V.value]
    rfl
  bound i := by
    apply le_trans _ (Nat.le_pow_clog (b := 2) (by decide) (2*d+2))
    cases on : H i <;> simp [total,odds,Sparse.bias,on]

def compile : Product.Meter.Implementation F D (odds H) (width d) :=
  ⟨V.field,V.base,V.addr,weights V⟩

theorem within (fee : V.Within p) : (compile V).Within (p+6) := by
  refine ⟨fun i xs h v ↦ (fee.field i xs h v).trans (Nat.le_add_right _ _),
    fun x ↦ (fee.base x).trans (Nat.le_add_right _ _),
    fun x ↦ (fee.addr x).trans (Nat.le_add_right _ _),?_⟩
  exact fun i _ ↦ Nat.add_le_add_right (fee.read i) 6

section Family

variable {P : Nat → Suite} {bits m q h N W d B : Nat → Nat}

abbrev Choices (bits q N d : Nat → Nat) := ∀ z, Nat → Seeds bits q N z → Fin (d z) → Bool

def distributions (H : Choices bits q N d) : Distributions bits q N d :=
  fun z k u ↦ odds (H z k u)

abbrev Software (F : Fields bits m q N W) (D : Tables bits m q N d) (H : Choices bits q N d) :=
  ∀ z k u, Tick (Program (F z k u) (D z k u) (H z k u))

variable {F : Fields bits m q N W} {D : Tables bits m q N d} {H : Choices bits q N d}

def catalog (V : Software F D H) : Catalog F D (distributions H) (fun z ↦ width (d z)) :=
  fun z k u ↦ ⟨compile (V z k u).value,(V z k u).steps+6⟩

def Ready (V : Software F D H) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ u,
    (V z k u).steps ≤ p z ∧ (V z k u).value.Within (p z)

theorem fast {V : Software F D H} (pd : PolyBound d) (ok : Ready V) :
    Fast (catalog V) := by
  obtain ⟨p,pp,fee⟩ := ok
  refine ⟨pd,(((PolyBound.const 2).mul pd).add (PolyBound.const 2)).clog_two,
    _,pp.add (PolyBound.const 6),?_⟩
  intro z k hk u
  exact ⟨Nat.add_le_add_right (fee z k hk u).1 6,within _ (fee z k hk u).2⟩

variable (F : Fields bits m q N W) (D : Tables bits m q N d) (H : Choices bits q N d)
    (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Covered (B : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ u, ∀ v ∈ Joint.scored k (Joint.outputs J hh K e f A z k u),
    ∃ s r, Few (H z k u) (D z k u) (limits (F z k u) k v) s r ∧ factor (d z) s r ≤ B z

theorem Covered.every (ok : Covered F D H J hh K e f A B) :
    Every F D (distributions H) J hh K e f A B := by
  intro z k hk u v hit
  obtain ⟨s,r,h,room⟩ := ok z k hk u v hit
  exact h.dense room

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit)

theorem Covered.rare (ok : Covered F D H J hh K e f A B) :
    UniformSmall (magnitude (misses F D (distributions H) J hh K e f A S B)) :=
  Every.rare _ _ _ _ _ _ _ _ _ S (Covered.every _ _ _ _ _ _ _ _ _ ok)

end Family

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product.Mixed
