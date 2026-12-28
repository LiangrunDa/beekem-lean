module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCircle
public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingLocalSecure
public import Proofs.BeeKEM.Security.PhasePrivateShard

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Rotation

open IdealSecret SingleChallenge Wide Wide.Select MeasureTheory
open Phase.Private (Original Tagged)
open Phase.Learning
open Phase.Learning.BatchFit.Prune
open Polar.Stagger (Dispatch States)
open Wide.Select.Meter (Actor)
open Cost (Tick)

variable {P : Nat → Suite} {bits m q r h u : Nat → Nat}

abbrev Raw (P : Nat → Suite) (bits m r : Nat → Nat) :=
  Phase.Private.DrawCode r (fun z ↦ Dispatch (P z) (bits z) (m z))

abbrev Flex (P : Nat → Suite) (bits m q r : Nat → Nat) :=
  Phase.Private.DrawCode r (fun z ↦
    (Wide.Slot (q z) → (P z).PK) → Tick (Dispatch (P z) (bits z) (m z)))

def direct (A : Raw P bits m r) : Original P bits m (States P bits m) r :=
  fun z i ↦ ⟨(A z i).value.machine,(A z i).steps+3⟩

def tagged (T : Flex P bits m q r) : Tagged P bits m q (States P bits m) r :=
  fun z i ↦ ⟨fun tags ↦
    let C := (T z i).value tags
    ⟨C.value.machine,C.steps+3⟩,(T z i).steps+2⟩

def Paid (q u : Nat → Nat) (A : Raw P bits m r) : Prop :=
  ∀ z i, (A z i).steps ≤ u z ∧ (A z i).value.Fits (q z+1) (u z)

def PaidTags (u : Nat → Nat) (T : Flex P bits m q r) : Prop :=
  ∀ z i, (T z i).steps ≤ u z ∧ ∀ tags, ((T z i).value tags).steps ≤ u z ∧
    ((T z i).value tags).value.Fits (q z+1) (u z)

theorem direct_fast {A : Raw P bits m r} (pq : PolyBound q) (pu : PolyBound u)
    (ok : Paid q u A) : Phase.Private.RawFast q (direct A) :=
  ⟨⟨_,pu.add (PolyBound.const 3),fun z i ↦ Nat.add_le_add_right (ok z i).1 _⟩,
    _,Dispatch.cost_poly (pq.add (PolyBound.const 1)) pu,fun z i ↦ (ok z i).2.within⟩

theorem tagged_fast {T : Flex P bits m q r} (pq : PolyBound q) (pu : PolyBound u)
    (ok : PaidTags u T) : Phase.Private.FlexFast (tagged T) := by
  refine ⟨⟨_,pu.add (PolyBound.const 2),fun z i ↦ Nat.add_le_add_right (ok z i).1 _⟩,
    _,Dispatch.cost_poly (pq.add (PolyBound.const 1)) pu,?_⟩
  intro z i tags
  obtain ⟨time,fits⟩ := (ok z i).2 tags
  refine ⟨?_,fits.within⟩
  change ((T z i).value tags).steps+3 ≤ Dispatch.cost (q z+1) (u z)
  unfold Dispatch.cost
  omega

theorem full {X : Derived.Actors P bits m q}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    (cfg : ∀ z tags, ∃ C : Dispatch (P z) (bits z) (m z), X z tags = C.machine.player (q z+1)) :
    Shard.Full (Polar.Stagger.Roster.one q) hh K e f X
      (Sampling.Home.rules bits m q (fun _ ↦ 1)) 0 := by
  intro z k _ d
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  have lim (tags) : Game.QueryBound (X z tags) (q z+1) := by
    obtain ⟨C,eq⟩ := cfg z tags
    rw [eq]
    exact C.machine.queryBound _
  rw [Joint.outputs,Sampling.Home.scored_eq _ _ lim]
  apply Sampling.Home.buckets (Sampling.Home.cycleMenu (m z))
  rintro t ⟨win,ω,b,rfl⟩
  obtain ⟨C,eq⟩ := cfg z (Derived.tags ω.1)
  simp only [Joint.run,eq] at win ⊢
  exact Sampling.Home.of_scored
    (Sampling.Roster.scored_machine C D (f z) k (fun _ ↦ b) ω _ _ win).visible
    ((C.machine.queryBound _).length _ _ _ _)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (S : Sampling.Setup P bits) (hh : ∀ z, 0 < h z) (pm : PolyBound m) (pq : PolyBound q)

local notation "tables" => Sampling.Home.programs bits m q (fun _ ↦ 1)
local notation "rows" => Sampling.Home.classes_poly pm
local notation "width" => Sampling.Home.fields_poly pm pq
local notation "prepared" => Sampling.Home.ready bits m (fun _ ↦ 1) pq
local notation "bank" => Sampling.Home.directory bits pm pq
local notation "J" => Polar.Stagger.Roster.one q

theorem raw_scope (A : Raw P bits m r) :
    Phase.Private.Covered r bank J hh S.K S.e S.S (fun _ ↦ Data.unchanged)
      (fun i z _ ↦ Phase.Private.rawPlayer q (direct A) i z) :=
  Phase.Private.shards tables pm pq rows width prepared
    (fun i z _ ↦ Actor.originals_limit q (Phase.Private.fix (direct A) i) z)
    (fun _ ↦ full fun _ _ ↦ ⟨_,rfl⟩)

theorem flex_scope (T : Flex P bits m q r) :
    Phase.Private.Covered r bank J hh S.K S.e S.S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (Phase.Private.flexPlayer (tagged T)) :=
  Phase.Private.shards tables pm pq rows width prepared
    (fun i ↦ Actor.tagged_limit (Phase.Private.fix (tagged T) i))
    (fun _ ↦ full fun _ _ ↦ ⟨_,rfl⟩)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem training :
    ∀ i d, Oracle.RandomBits.SameTraining (bank i d).plan J P h :=
  Shard.Unary.sameTraining tables pm pq rows width prepared

end Observe.Windows.Rotation

end Proofs.BeeKEM.Security.Live.Agreement
