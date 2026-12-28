module

public import Proofs.BeeKEM.Security.PhaseCostByKeyUnion
public import Proofs.BeeKEM.Security.PhaseCostByKeyEmbed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.ByKey.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Cost (Tick)
open Lottery (Short)

open Phase.Auto (Cuts)
open MeasureTheory SingleChallenge Batch.Path

namespace Fallback

open Pack.Keyed.Meter (Directory Panel)
open Pack.Keyed.Meter

variable {P : Nat → Suite} {bits m q h N B s : Nat → Nat}

abbrev Plain (m q h B s : Nat → Nat) :=
  ∀ z, Directory Empty (m z) (q z) (h z) (B z) (s z)

abbrev Tags (m q h B s : Nat → Nat) :=
  ∀ z, Directory (Wide.Slot (q z)) (m z) (q z) (h z) (B z) (s z)

def doubled (B : Nat → Nat) := fun z ↦ B z + B z

theorem doubled_poly (p : PolyBound B) : PolyBound (doubled B) := p.add p

variable (P : Nat → Suite) (C : Plain m q h B s) (T : Tags m q h B s)
    {U : Grouped.Scheme bits m q N B} (V : Grouped.Meter.Generators U)

def first (U : Grouped.Scheme bits m q N B) : ByKey.Original P bits m q h N B :=
  fun z k d ↦ (C z).policy (P z) (U z k d) Empty.elim

def tagged (U : Grouped.Scheme bits m q N B) : ByKey.Tagged P bits m q h N B :=
  fun z k d ↦ (T z).policy (P z) (U z k d)

def raw (U : Grouped.Scheme bits m q N B) : ByKey.Original P bits m q h N (doubled B) :=
  Combine.raw (first P C U) (Embed.scheme P h U)

def flex (U : Grouped.Scheme bits m q N B) : ByKey.Tagged P bits m q h N (doubled B) :=
  Combine.flex (tagged P T U) (ByKey.lift (Embed.scheme P h U))

def original : RawGenerators (raw P C U) :=
  fun z k d ↦
    let a := V z k d
    let f := (C z).routine (P z) a.value Empty.elim
    ⟨Union.routine f (Embed.routine (P z) (h z) a.value),a.steps+6⟩

def exported : FlexGenerators (flex P T U) :=
  fun z k d ↦
    let a := V z k d
    let f := (T z).builder (P z) a.value
    ⟨Union.build f (Builder.constant (Embed.routine (P z) (h z) a.value)),a.steps+6⟩

theorem raw_fast (ps : PolyBound s) (fast : Grouped.Meter.Fast V) :
    RawFast (original P C V) := by
  obtain ⟨p,pp,fee⟩ := fast
  refine ⟨_,((Panel.price_poly ps pp).add pp).add (PolyBound.const 4),?_⟩
  intro z k hk d
  obtain ⟨a,w⟩ := fee z k hk d
  have e := Directory.plain_within (V z k d).value (C z) (P z) w
  refine ⟨?_,Union.routine_within _ _ e (Embed.routine_within _ _ w)⟩
  change (V z k d).steps + 6 ≤ Panel.price (s z) (p z) + p z + 4
  unfold Panel.price
  omega

theorem flex_fast (ps : PolyBound s) (fast : Grouped.Meter.Fast V) :
    FlexFast (exported P T V) := by
  obtain ⟨p,pp,fee⟩ := fast
  refine ⟨_,((Panel.price_poly ps pp).add pp).add (PolyBound.const 4),?_⟩
  intro z k hk d
  obtain ⟨a,w⟩ := fee z k hk d
  have e := Directory.tagged_within (V z k d).value (T z) (P z) w
  refine ⟨?_,Union.build_within e (Builder.constant_within (Embed.routine_within _ _ w))⟩
  change (V z k d).steps + 6 ≤ Panel.price (s z) (p z) + p z + 4
  unfold Panel.price
  omega

theorem raw_shared (U : Grouped.Scheme bits m q N B) :
    Combine.Shared (ByKey.lift (first P C U)) (ByKey.lift (Embed.scheme P h U)) :=
  ⟨fun _ _ _ _ ↦ rfl,fun _ _ _ _ ↦ rfl⟩

theorem flex_shared (U : Grouped.Scheme bits m q N B) :
    Combine.Shared (tagged P T U) (ByKey.lift (Embed.scheme P h U)) :=
  ⟨fun _ _ _ _ ↦ rfl,fun _ _ _ _ ↦ rfl⟩

variable {P} {J : Cuts q N} {A : Derived.Actors P bits m q}

theorem raw_reads (ok : Grouped.Reads J U A) : Reads J (ByKey.lift (raw P C U)) A := ok

theorem flex_reads (ok : Grouped.Reads J U A) : Reads J (flex P T U) A := ok

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}

theorem raw_rare_error (ok : Grouped.RareError J U hh K e S f A) :
    RareError J (ByKey.lift (raw P C U)) hh K e S f A :=
  Combine.rare_error (raw_shared P C U) ((Embed.rare_error J U hh K e S f A).mpr ok)

theorem raw_low (ok : Grouped.Low J U hh K e S f A) :
    Low J (ByKey.lift (raw P C U)) hh K e S f A :=
  Combine.low (raw_shared P C U) ((Embed.low J U hh K e S f A).mpr ok)

theorem raw_rare_scored (ok : Grouped.RareScored J U hh K e S f A) :
    RareScored J (ByKey.lift (raw P C U)) hh K e S f A :=
  Combine.rare_scored (raw_shared P C U) ((Embed.rare_scored J U hh K e S f A).mpr ok)

theorem flex_rare_error (ok : Grouped.RareError J U hh K e S f A) :
    RareError J (flex P T U) hh K e S f A :=
  Combine.rare_error (flex_shared P T U) ((Embed.rare_error J U hh K e S f A).mpr ok)

theorem flex_low (ok : Grouped.Low J U hh K e S f A) :
    Low J (flex P T U) hh K e S f A :=
  Combine.low (flex_shared P T U) ((Embed.low J U hh K e S f A).mpr ok)

theorem flex_rare_scored (ok : Grouped.RareScored J U hh K e S f A) :
    RareScored J (flex P T U) hh K e S f A :=
  Combine.rare_scored (flex_shared P T U) ((Embed.rare_scored J U hh K e S f A).mpr ok)

end Fallback

end Proofs.BeeKEM.Security.Live.Phase.ByKey.Meter
