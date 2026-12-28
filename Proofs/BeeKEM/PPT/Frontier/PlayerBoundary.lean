module

public import Proofs.BeeKEM.PPT.Frontier.Separation

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Live Live.Wide Live.Wide.Select Levels
open Live.Phase.Private (Original RawFast fix rawPlayer)
open Live.Wide.Select.Meter (Actor)

variable (P : ℕ → Suite) (bits m q : ℕ → ℕ)

private def immediate (f : ℕ → Bool) : Original P bits m (fun _ ↦ Unit) (fun _ ↦ 0) :=
  fun z _ ↦ ⟨⟨fun _ ↦ ⟨(),1⟩,fun _ ↦ ⟨.inl (f z),1⟩,fun _ _ ↦ ⟨(),1⟩⟩,1⟩

private theorem immediate_fast (f : ℕ → Bool) : RawFast q (immediate P bits m f) := by
  refine ⟨⟨_,PolyBound.const 1,fun _ _ ↦ le_rfl⟩,_,PolyBound.const 1,?_⟩
  intro z i
  exact Actor.within_of_steps _ _ (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl)

private theorem immediate_public (f : ℕ → Bool) (z j : ℕ) :
    Redact.PublicOnly (fix (immediate P bits m f) j z) (q z+1) := by
  intro _ _ _ _ _ h
  cases h

theorem raw_fast_boundary_laws {ι : Type} [Countable ι] (μ : ι → ℕ → PMF Word) :
    ∃ (f : ℕ → Bool) (A : Original P bits m (fun _ ↦ Unit) (fun _ ↦ 0)),
      RawFast q A ∧
      (∀ z j, Redact.PublicOnly (fix A j z) (q z+1)) ∧
      (∀ j z y, rawPlayer q A j z y = .stop (f z)) ∧
      ∀ t : PPT.Test, Cslib.Crypto.IsPPTTest t → ∀ a : ι, ∀ n : ℕ,
        ∃ z ≥ n, ((μ a z).bind (t z) (f z)).toReal ≤ 1 / 2 := by
  obtain ⟨g,_,hard⟩ := tick_half_laws μ
  let f := fun z ↦ (g z).value
  exact ⟨f,immediate P bits m f,immediate_fast P bits m q f,
    immediate_public P bits m q f,fun _ _ _ ↦ rfl,hard⟩

theorem raw_fast_boundary (μ : ℕ → PMF Word) :
    ∃ (f : ℕ → Bool) (A : Original P bits m (fun _ ↦ Unit) (fun _ ↦ 0)),
      RawFast q A ∧
      (∀ z j, Redact.PublicOnly (fix A j z) (q z+1)) ∧
      (∀ j z y, rawPlayer q A j z y = .stop (f z)) ∧
      ∀ t : PPT.Test, Cslib.Crypto.IsPPTTest t → ∀ n : ℕ,
        ∃ z ≥ n, ((μ z).bind (t z) (f z)).toReal ≤ 1 / 2 := by
  obtain ⟨f,A,fast,publicOnly,stop,hard⟩ :=
    raw_fast_boundary_laws P bits m q (fun (_ : Unit) ↦ μ)
  exact ⟨f,A,fast,publicOnly,stop,fun t ht ↦ hard t ht ()⟩

theorem raw_fast_not_ppt (μ : ℕ → PMF Word) :
    ∃ (f : ℕ → Bool) (A : Original P bits m (fun _ ↦ Unit) (fun _ ↦ 0)),
      RawFast q A ∧
      (∀ z j, Redact.PublicOnly (fix A j z) (q z+1)) ∧
      (∀ j z y, rawPlayer q A j z y = .stop (f z)) ∧
      ¬ ∃ t : PPT.Test, Cslib.Crypto.IsPPTTest t ∧
        ∃ n : ℕ, ∀ z ≥ n, (μ z).bind (t z) = PMF.pure (f z) := by
  obtain ⟨f,A,fast,publicOnly,stop,hard⟩ := raw_fast_boundary P bits m q μ
  refine ⟨f,A,fast,publicOnly,stop,?_⟩
  rintro ⟨t,ht,n,exactFrom⟩
  obtain ⟨z,hz,bad⟩ := hard t ht n
  rw [exactFrom z hz] at bad
  norm_num [PMF.pure_apply_self] at bad

end Proofs.BeeKEM.Security.PPT.Frontier
