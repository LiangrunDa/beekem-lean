module

public import Proofs.BeeKEM.Security.CommonPackFeatureFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature

variable {α : Type} {m q B W : Nat}

theorem exists_iff (F : Feature m q W) (trace : α → Transcript (User m))
    (use : Access m) (k : Nat) (pos : 0 < B) :
    (∃ T : Table m q B W, ∀ a,
      (((T.online F).planWith throughRow).earliest pos k use).ok (trace a) = true) ↔
    ∃ group : α → Fin B, (F.data trace group use).LocalChecks k := by
  constructor
  · rintro ⟨T,ok⟩
    let plan := (T.online F).planWith throughRow
    refine ⟨fun a ↦ plan.first pos k use (trace a),
      (F.covers_iff _ _ _ _).mpr ⟨T,fun a ↦ ?_⟩⟩
    exact (fits_iff ..).mp (ok a)
  rintro ⟨g,test⟩
  obtain ⟨T,good⟩ := (F.covers_iff _ _ _ _).mp test
  exact ⟨T,fun a ↦ (RowPlan.earliest_iff ..).mpr ⟨g a,good a⟩⟩

abbrev Tables (m q B W : Nat → Nat) := ∀ z, Nat → Table (m z) (q z) (B z) (W z)

structure Schema (m q B W : Nat → Nat) where
  pos : ∀ z, 0 < B z
  field : ∀ z, Nat → Feature (m z) (q z) (W z)
  use : Compile.Schedule m

namespace Schema

variable {α : Nat → Nat → Type} {m q B W : Nat → Nat} (D : Schema m q B W)

def schedule (T : Tables m q B W) : Online.Schedule m q B :=
  ⟨D.pos,fun z k ↦ (T z k).online (D.field z k),fun _ _ ↦ throughRow,
    fun _ _ ↦ causal_through,D.use⟩

def jobs (trace : ∀ z k, α z k → Transcript (User (m z)))
    (group : ∀ z k, α z k → Fin (B z)) : Family α m q B W :=
  ⟨D.pos,trace,group,D.field,D.use⟩

def Classifies (trace : ∀ z k, α z k → Transcript (User (m z))) : Prop :=
  ∃ group : ∀ z k, α z k → Fin (B z), ∀ z k, 1 ≤ k →
    ((D.field z k).data (trace z k) (group z k) (D.use z k)).LocalChecks k

theorem classifies_iff (trace : ∀ z k, α z k → Transcript (User (m z))) :
    D.Classifies trace ↔ ∃ T, ∀ z k, 1 ≤ k → ∀ a, (D.schedule T).Qualifies z k (trace z k a) := by
  constructor
  · rintro ⟨g,ok⟩
    let G := D.jobs trace g
    obtain ⟨R⟩ := G.jobs.samples_exist
    have accepted : R.Checked := R.checked_iff_local.mpr ok
    refine ⟨G.table R,fun z k hk a ↦ ?_⟩
    exact (G.qualifies R z k (trace z k a)).mpr (R.qualifies accepted z k hk a)
  rintro ⟨T,ok⟩
  let F := D.schedule T
  let plan (z k : Nat) := (F.table z k).planWith (F.slice z k)
  refine ⟨fun z k a ↦ (plan z k).first (D.pos z) k (D.use z k) (trace z k a),?_⟩
  intro z k hk
  refine ((D.field z k).covers_iff _ _ _ _).mpr ⟨T z k,fun a ↦ ?_⟩
  exact (fits_iff ..).mp ((F.qualifies_iff z k _).mp (ok z k hk a))

abbrev Programs := ∀ z k, Program (D.field z k)

def Fast (V : D.Programs) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → (V z k).Within (p z)

def bundle (T : Tables m q B W) (V : D.Programs) (U : Compile.Readers D.use) :
    Meter.Bundle (D.schedule T) :=
  ⟨fun z k ↦ (T z k).routine (V z k),fun _ _ ↦ Meter.Slicer.through,U⟩

theorem cheap (T : Tables m q B W) (pq : PolyBound q) {V : D.Programs}
    {U : Compile.Readers D.use} (fast : D.Fast V) (access : Meter.AccessFast U) :
    (D.bundle T V U).Cheap := by
  obtain ⟨p,poly,price⟩ := fast
  exact ⟨⟨_,poly.add (PolyBound.const 6),fun z k hk ↦
      (T z k).within (V z k) (price z k hk)⟩,
    ⟨_,Meter.Slicer.price_poly pq,fun _ _ _ ↦ Meter.Slicer.through_within⟩,access⟩

end Schema
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature
