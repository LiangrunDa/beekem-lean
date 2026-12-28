module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossForwardBound
public import Proofs.BeeKEM.Security.PhaseLearningColorSparse

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Forward

open IdealSecret SingleChallenge Wide Wide.Select Wide.Select.Timing
open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune
open Phase.Learning.BatchFit.Prune.Filtered
open Common.Pack

variable {m q k d W n L : Nat} {i j a b : Wide.Slot q} {x : User m}
    {s : View} {t v : Trace m} {xs : Set (Trace m)} {use : Common.Access m}

open Neighborhood (Coord)
open VCD.Input.Training

def Backlog (q d : Nat) (xs : Set (Trace m)) : Prop :=
  ∀ t ∈ xs, ∃ pending : Finset (Coord m q), pending.card ≤ d ∧
    ∀ c, c ∉ pending → ∀ v ∈ xs, Posted v c → Confirmed t c

variable {F : Feature m q W}

def support (w : Coord m q → Bool) := Finset.univ.filter fun c ↦ w c = true

theorem support_injective : Function.Injective (support (m := m) (q := q)) := by
  intro x y eq
  funext a
  exact Bool.eq_iff_iff.mpr (by simpa [support] using Finset.ext_iff.mp eq a)

theorem forecast {a : Coord m q → Bool} (ok : Backlog q d xs)
    (real : ∀ t ∈ xs, Actual t.dag t.log ∧ BeePred t.dag k t.log)
    (step : ∃ t ∈ xs, VCD.Input.restrict (VCD.relevant F k xs)
       (VCD.side F k false t) = a) : (support a).card ≤ d := by
  obtain ⟨t,h,rfl⟩ := step
  obtain ⟨pending,size,ack⟩ := ok t h
  refine (Finset.card_le_card ?_).trans size
  intro c mem
  have hit := (Finset.mem_filter.mp mem).2
  by_contra off
  by_cases here : VCD.relevant F k xs c
  · rw [VCD.Input.restrict,ite_eq_left here] at hit
    obtain ⟨u,_,v,hv,opposed⟩ := here
    simp only [clash,Bool.and_eq_true] at opposed
    have low := opposed.1.1
    have yes := confirmed (ack c off v hv (posted low)) (real t h).1 (real t h).2
    change (!Labeling.permitted k t c) = true at hit
    simp [yes] at hit
  simp [VCD.Input.restrict,here] at hit

theorem Backlog.sparse (ok : Backlog q d xs)
    (real : ∀ t ∈ xs, Actual t.dag t.log ∧ BeePred t.dag k t.log)
    (F : Feature m q W) : VCD.Input.sparse F k xs (Neighborhood.size m q d) := by
  classical
  intro s f _ edges
  have small (x : s) : (support x.val).toList.length ≤ d := by
    rw [Finset.length_toList]
    obtain ⟨a,b,⟨t,h,rfl,rfl⟩,eq,_⟩ := edges x.val x.property
    exact forecast (F := F) ok real ⟨t,h,eq⟩
  have inject : Function.Injective
      (fun x : s ↦ Labeling.encodeList d (support x.val).toList) := by
    intro x y equal
    apply Subtype.ext
    apply support_injective
    have same := congrArg (Neighborhood.changes m q d) equal
    simpa only [Labeling.decode_encodeList (small x),Labeling.decode_encodeList (small y),
      Finset.toList_toFinset] using same
  simpa using Fintype.card_le_of_injective _ inject

theorem Backlog.width (ok : Backlog q d xs)
    (real : ∀ t ∈ xs, Actual t.dag t.log ∧ BeePred t.dag k t.log)
    (Y : Fin n → Trace m) (sub : Set.range Y ⊆ xs) :
    Panel.width q k Y ≤ Neighborhood.size m q d :=
  (Panel.compares q k Y).lower (Panel.drawn q k Y)
    (VCD.Input.Ordinary.sparse_sub (ok.sparse real (VCD.Input.Ordinary.observation m q)) sub)

end Observe.Windows.Cross.Projection.Forward

end Proofs.BeeKEM.Security.Live.Agreement
