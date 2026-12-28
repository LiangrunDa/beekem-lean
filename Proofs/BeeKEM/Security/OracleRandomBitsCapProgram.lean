module

public import Proofs.BeeKEM.Security.PhaseLearningPruneCapSupport
public import Proofs.BeeKEM.Security.PhaseCostPruneAtomicSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Cap

open MeasureTheory IdealSecret Wide Wide.Select
open Wide.Select.Meter (Actor)
open Lottery (RawPolicy FlexPolicy)
open Lottery.Audit (RawClass FlexClass)
open FixedCoins (Bounded)
open Batch.Path (Sources)

variable {bits m q N W : Nat → Nat} {F : Fields bits m q N W}

def programs (V : Programs F) : Programs (fields F) := fun z k d ↦
  let r := V z (cap (q z+1) k) d
  ⟨r.value,r.steps + 5⟩

theorem programs_steps (V : Programs F) (z k : Nat) (d : Seeds bits q N z) :
    (programs V z k d).steps = (V z (cap (q z+1) k) d).steps + 5 := rfl

theorem ready (V : Programs F) (ok : Greedy.Meter.Ready V) :
    Greedy.Meter.Ready (programs V) := by
  obtain ⟨p,pp,within⟩ := ok
  refine ⟨_,pp.add (PolyBound.const 5),?_⟩
  intro z k pos d
  obtain ⟨build,call⟩ := within z _ (cap_pos (q z+1) pos) d
  exact ⟨Nat.add_le_add_right build _,fun i xs len views ↦
    (call i xs len views).trans (Nat.le_add_right _ _)⟩

variable {P : Nat → Suite} {σ : Nat → Type} {h : Nat → Nat}
    {J : Phase.Auto.Cuts q N}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {hh : ∀ z, 0 < h z}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}

theorem bounded {A : Derived.Actors P bits m q}
    (lim : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (ok : Bounded J hh K e S f A F) :
    Bounded J hh K e S f A (fields F) := by
  obtain ⟨r,err,small,active⟩ := ok
  exact ⟨r,amount q err,rare q small,supported lim active⟩

theorem raw_class {Z : RawPolicy P bits m σ} {A : Wide.Actors P bits m}
    (allow : RawClass Z q A)
    (ok : Bounded J hh K e S f (fun z _ ↦ A z) F) :
    Bounded J hh K e S f (fun z _ ↦ A z) (fields F) := by
  obtain ⟨actor,_,rfl⟩ := allow
  exact bounded (fun z _ ↦ Actor.originals_limit q actor z) ok

theorem flex_class {Z : FlexPolicy P bits m q σ} {A : Derived.Actors P bits m q}
    (allow : FlexClass Z A) (ok : Bounded J hh K e S f A F) :
    Bounded J hh K e S f A (fields F) := by
  obtain ⟨actor,_,rfl⟩ := allow
  exact bounded (Actor.tagged_limit actor) ok

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Cap
