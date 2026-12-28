module

public import Proofs.BeeKEM.Security.SelectLevelsCommon
public import Proofs.BeeKEM.Security.SelectLevelsTarget
public import Proofs.BeeKEM.Security.LiveAgreementWindowsChronoCut

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {L : Nat}

namespace Evidence

variable {C : Set (Evidence m q h)} {i : Slot q}

def InputsReady (C : Set (Evidence m q h)) (i : Slot q) : Prop :=
  ∀ E ∈ C, ∀ l ps, (E.inputs i)[l]? = some ps → l+1 < h → ∀ s ∈ ps,
    ∃ a ∈ s, old i a ∧ (gather C).optimal.mark a = true

theorem common_inputs (hh : 0 < h) (row : ∀ E ∈ C, E.row i = true) :
    (gather C).Derives i (h-1) ↔ InputsReady C i := by
  rw [derives_iff, next_iff (by omega : h-1 < h), Nat.sub_add_cancel hh]
  constructor
  · intro ok E mem l ps get low s hs
    exact ok.2 l _ (gather_get i (by omega)) low s
      (Finset.mem_toList.mpr (mem_demands.mpr ⟨E,mem,ps,get,hs⟩))
  intro ok
  classical
  refine ⟨fun _ ↦ decide_eq_true row,?_⟩
  intro l ps get low s hs
  obtain rfl := Option.some.inj (get.symm.trans (gather_get i (by omega)))
  obtain ⟨E,mem,xs,found,inside⟩ := mem_demands.mp (Finset.mem_toList.mp hs)
  exact ok E mem l xs found low s inside

noncomputable def sharedProfile (C : Set (Evidence m q h)) (i : Slot q) : Profile m q :=
  trim h i (gather C).optimal

theorem shared_valid {E : Evidence m q h} (mem : E ∈ C) (i : Slot q) :
    E.Valid (sharedProfile C i) :=
  ((gather_valid (gather C).optimal_le).mp (gather C).optimal_valid E mem).trim i

theorem shared_deep (proof : (gather C).Derives i (h-1)) :
    (sharedProfile C i).keep i = h := by
  have hit : (gather C).full i = true := by
    rw [full, gather_length, ← derives_iff]
    exact proof
  simp only [sharedProfile, trim, le_refl, ↓reduceIte, full_keep _ _ hit, min_self]

end Evidence

namespace Groups

variable (part : Partition m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q) (i : Slot q)

def transcript (x : Draw P m q h) (y : Nat → Bits n) :=
  Public.visible (((generate m q h hh K e).derived f).game.run (A (Derived.tags x)) k
    (fun _ ↦ false) (x,y))

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

def reached (r : Fin L) : Set (Evidence m q h) :=
  {E | ∃ (x : Draw P m q h) (y : Nat → Bits n), draws S m q h {x} ≠ 0 ∧
    let t := transcript hh K e f k A x y
    Screen.Accept k i.val t ∧ part i t = r ∧ E = Evidence.observe k t (HeaderLog.equalities (table x))}

theorem row_allowed (r : Fin L) : ∀ E ∈ reached part hh K e f k A i S r, E.row i = true := by
  rintro _ ⟨x,y,_,hit,_,rfl⟩
  let t := transcript hh K e f k A x y
  have actual : Timing.Actual t.dag t.log :=
    Timing.actual_derived (generate m q h hh K e) k (x,y) (fun _ ↦ false) (A (Derived.tags x)) f
  obtain ⟨u,c,ask⟩ := hit.2.1
  exact Agreement.Observe.Windows.Chrono.target_permitted (t := t) actual hit.1.1
    ⟨⟨u,c,rfl,ask⟩,hit.2.2⟩

noncomputable def canonical : Groups m q L where
  part := part
  profile r := Evidence.sharedProfile (reached part hh K e f k A i S r) i

theorem canonical_bound (r : Fin L) (j : Slot q) :
    ((canonical part hh K e f k A i S).profile r).keep j ≤ h :=
  Evidence.trim_bound h i _ j

theorem canonical_later (r : Fin L) (j : Slot q) (later : i < j) :
    ((canonical part hh K e f k A i S).profile r).keep j = 0 :=
  ite_eq_right later.not_ge

def Compatible : Prop :=
  ∀ r, Evidence.InputsReady (reached part hh K e f k A i S r) i

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]

theorem covers_iff (profile : Fin L → Profile m q) :
    (Groups.mk part profile).Covers hh K e f k A i S ↔
      ∀ r, h ≤ (profile r).keep i ∧ ∀ E ∈ reached part hh K e f k A i S r, E.Valid (profile r) := by
  constructor
  · intro ok r
    refine ⟨ok.1 r,?_⟩
    rintro _ ⟨x,y,mass,hit,rfl,rfl⟩
    exact ae_iff_of_countable.mp ok.2 x mass y hit
  intro ok
  refine ⟨fun r ↦ (ok r).1, ae_iff_of_countable.mpr fun x mass y hit ↦ ?_⟩
  exact (ok _).2 _ ⟨x,y,mass,hit,rfl,rfl⟩

theorem canonical_covers (ok : Compatible part hh K e f k A i S) :
    (canonical part hh K e f k A i S).Covers hh K e f k A i S := by
  apply (covers_iff part hh K e f k A i S _).mpr
  intro r
  have proof := (Evidence.common_inputs hh (row_allowed part hh K e f k A i S r)).mpr (ok r)
  exact ⟨(Evidence.shared_deep proof).ge, fun _ mem ↦ Evidence.shared_valid mem i⟩

theorem compatible_iff :
    Compatible part hh K e f k A i S ↔
      ∃ profile, (Groups.mk part profile).Covers hh K e f k A i S := by
  refine ⟨fun ok ↦ ⟨_,canonical_covers part hh K e f k A i S ok⟩,?_⟩
  rintro ⟨profile, ok⟩ r
  rw [← Evidence.common_inputs hh (row_allowed part hh K e f k A i S r),
    Evidence.common_iff hh]
  exact ⟨profile r,(covers_iff part hh K e f k A i S profile).mp ok r⟩

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
