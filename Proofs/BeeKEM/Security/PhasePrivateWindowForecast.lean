module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBucketMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N n a : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

open Pack.Labeling (Limits Buckets Site coor)
open Neighborhood (Coord value)
open Joint (limits)
open Peel.Product
open Sampler.Bucket (Layout)

structure Forecast (m q : Nat) where
  initial : User m → Tick (Bool × Bool)
  row : Wide.Slot q → List (Query (User m)) → Tick (Bool × Bool)

namespace Forecast

section Local

variable {m q : Nat} (D : Forecast m q)

def length (m q : Nat) := (m+1+(q+1))*2

def encode : Bool × Bool ≃ Fin 4 :=
  (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv

def number (c : Coord m q) (b : Bool) : Fin (length m q) :=
  finProdFinEquiv (finSumFinEquiv c,finTwoEquiv.symm b)

def position (i : Fin (length m q)) : Coord m q :=
  finSumFinEquiv.symm (finProdFinEquiv.symm i).1

def mode (i : Fin (length m q)) : Bool := finTwoEquiv (finProdFinEquiv.symm i).2

theorem position_number (c : Coord m q) (b : Bool) : position (number c b) = c := by
  simp only [position,number,Equiv.symm_apply_apply]

theorem mode_number (c : Coord m q) (b : Bool) : mode (number c b) = b := by
  simp only [mode,number,Equiv.symm_apply_apply,Equiv.apply_symm_apply]

def field : Feature m q 4 := ⟨fun i xs ↦ encode (D.row i xs).value⟩

def lookup : Site m q → Tick (Bool × Bool)
  | .inl x => D.initial x
  | .inr (_,xs) => ⟨encode.symm ((Feature.unpack 4 xs).getD 0),9⟩

def predict (t : Transcript (User m)) : Coord m q → Bool × Bool
  | .inl x => (D.initial x).value
  | .inr i => (D.row i (Pack.throughRow i t.log)).value

def groups : Buckets m q (length m q) where
  base s := (D.lookup s).value.1
  bit s := some (number (coor s) (D.lookup s).value.2)

def addr (t : Transcript (User m)) (c : Coord m q) := number c (D.predict t c).2

theorem lookup_site (k : Nat) (t : Transcript (User m)) (c : Coord m q) :
    (D.lookup ((limits D.field k t).atSite c)).value = D.predict t c := by
  cases c with
  | inl x => rfl
  | inr i =>
    simp only [limits, Limits.atSite, Pack.Labeling.siteOf,lookup,field,Feature.cut,
      Feature.unpack_key, Option.getD_some, Equiv.symm_apply_apply,predict]

theorem bit_site (k : Nat) (t : Transcript (User m)) (c : Coord m q) :
    D.groups.bit ((limits D.field k t).atSite c) = some (D.addr t c) := by
  simp only [groups,Limits.coor_site,lookup_site,addr]

theorem injective (t : Transcript (User m)) : Function.Injective (D.addr t) :=
  Function.LeftInverse.injective (g := position) fun c ↦ position_number c _

theorem separated (k : Nat) (t : Transcript (User m))
    (clear : Common.clear q (Common.all m) k t = true) :
    D.groups.Separated (limits D.field k t) := by
  apply Buckets.separated_of_injective _ _ ((Joint.sound_iff t).mpr (Common.clear_iff.mp clear))
  intro c _
  refine ⟨_,D.bit_site k t c,?_⟩
  intro x eq
  rw [bit_site] at eq
  exact D.injective t (Option.some.inj eq).symm

end Local

end Forecast

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
