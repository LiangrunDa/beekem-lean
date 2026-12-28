module

public import Proofs.BeeKEM.Security.SelectLevelsReplayCompress

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open HeaderLog
open Cost (Tick scanBound scan_poly every every_steps)

structure Pool (m q h : Nat) (i : Slot q) where
  Ω : Type
  finite : Fintype Ω
  live : Nonempty Ω
  trial : Ω → Profile m q
  cap : ∀ x j, (trial x).keep j ≤ h
  deep : ∀ x, h ≤ (trial x).keep i

attribute [instance] Pool.finite Pool.live

variable {i : Slot q} {B W : Nat} (D : Pool m q h i) (hh : 0 < h) (pos : 0 < B)
    (models : Fin W → HeaderLog.Equality m q h) (k : Nat) (t : Transcript (User m))

namespace Pool

def Dense (B : Nat) : Prop :=
  Fintype.card D.Ω ≤ B * (successful D.trial hh models k t).card

noncomputable def sample (W : Nat) : Fin (length m q h W B) → D.Ω :=
  Classical.choose (compression D.trial hh W pos D.cap)

noncomputable def directory : Directory m q h (length m q h W B) W :=
  ⟨fun j ↦ D.trial (D.sample hh pos W j),models⟩

theorem ready : (D.directory hh pos models).Deep i :=
  fun j ↦ D.deep (D.sample hh pos W j)

theorem found_of_dense (large : D.Dense hh models k t B) :
    (D.directory hh pos models).found hh k t :=
  Classical.choose_spec (compression D.trial hh W pos D.cap) models k t large

theorem dense_of_point (v : D.Ω) (ok : ∀ b, (D.trial v).Admitted hh k t (models b))
    (le : Fintype.card D.Ω ≤ B) : D.Dense hh models k t B := by
  have mem := (successful_iff D.trial hh models k t v).mpr ok
  exact le.trans (Nat.le_mul_of_pos_right B (Finset.card_pos.mpr ⟨v,mem⟩))

theorem rejected_thin (no : (D.directory hh pos models).rejected hh k i t) :
    ¬ D.Dense hh models k t B :=
  fun large ↦ no.2.1 (D.found_of_dense hh pos models k t large)

end Pool

theorem length_poly {m q h W B : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pw : PolyBound W) (pb : PolyBound B) :
    PolyBound (fun z ↦ length (m z) (q z) (h z) (W z) (B z)) :=
  pb.mul ((bits_poly pq ph (Wide.Correct.count_poly pm pq ph) pw).add (PolyBound.const 1))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
