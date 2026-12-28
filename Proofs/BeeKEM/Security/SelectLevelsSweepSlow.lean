module

public import Proofs.BeeKEM.Security.SelectLevelsSweepInside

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

namespace Attention

open Concentration
open Replay.Mixed (Seed encode)

variable {d : Target.Selectors m q} {W : Law m} {C : References m q} {p r : PublicEvent m}
variable {R U : Nat → Nat} {a b : Nat}

def Slowly (P : (Nat → Nat) → Prop) :=
  ∃ U, Growing U ∧ ∀ R, Growing R → (∀ z, R z ≤ U z) → P R

def ArbitrarilySlow (P : (Nat → Nat) → Prop) :=
  ∀ U, Growing U → ∃ R, Growing R ∧ (∀ z, R z ≤ U z) ∧ P R

theorem growing_min (first : Growing U) (second : Growing R) :
    Growing (fun z ↦ min (U z) (R z)) := by
  refine ⟨fun _ _ le ↦ min_le_min (first.1 le) (second.1 le),
    fun z ↦ (min_le_left ..).trans (first.2.1 z),fun n ↦ ?_⟩
  obtain ⟨x,hx⟩ := first.2.2 n
  obtain ⟨y,hy⟩ := second.2.2 n
  exact ⟨max x y,fun z hz ↦ le_min (hx z (max_le_iff.mp hz).1) (hy z (max_le_iff.mp hz).2)⟩

theorem Slowly.arbitrary {P : (Nat → Nat) → Prop} (ok : Slowly P) : ArbitrarilySlow P := by
  obtain ⟨U,rise,good⟩ := ok
  intro V other
  have grow := growing_min rise other
  exact ⟨_,grow,fun _ ↦ min_le_right ..,good _ grow (fun _ ↦ min_le_left ..)⟩

theorem detectable_of_slow
    (few : ArbitrarilySlow fun R ↦ UniformSmall (mass q W (remaining W d R))) :
    Detectable W d := by
  intro p sub none
  obtain ⟨U,rise,inside⟩ := (show Diffuse W d p from ⟨sub,none⟩).inside_slow
  obtain ⟨R,_,le,small⟩ := few U rise
  refine (small.add (inside R le)).mono fun z k _ ↦ ?_
  let j := clipped q z k
  rw [mass,(W z j).split (p z j) (remaining W d R z j)]
  exact add_le_add ((W z j).mono fun _ h ↦ h.2) le_rfl

theorem detectable_iff_growing : Detectable W d ↔
    ∀ R, Growing R → UniformSmall (mass q W (remaining W d R)) := by
  constructor
  · intro ok R rise
    have diffuse := diffuse_remaining W d rise
    exact ok _ diffuse.1 diffuse.2
  intro all
  exact detectable_of_slow fun U rise ↦ ⟨U,rise,fun _ ↦ le_rfl,all U rise⟩

theorem detectable_iff_slow : Detectable W d ↔
    ArbitrarilySlow fun R ↦ UniformSmall (mass q W (remaining W d R)) :=
  ⟨fun ok U rise ↦ ⟨U,rise,fun _ ↦ le_rfl,detectable_iff_growing.mp ok U rise⟩,
    detectable_of_slow⟩

end Attention

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
