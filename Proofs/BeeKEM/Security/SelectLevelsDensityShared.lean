module

public import Proofs.BeeKEM.Security.SelectLevelsDensityExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Density

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near edits pending)
open Cover (touched)
open Levels.Retention (Good)
open RowBox (CloseTo changes)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {α : Type} [Fintype α]

def evidence (q h k : Nat) (J : Finset (Transcript (User m))) : Set (Evidence m q h) :=
  Evidence.byLog q h k '' (J : Set (Transcript (User m)))

theorem joint_iff {J : Finset (Transcript (User m))} :
    Evidence.Joint (evidence q h k J) i ↔
      ∃ M : Profile m q, h ≤ M.keep i ∧ ∀ t ∈ J, (Evidence.byLog q h k t).Valid M := by
  simp only [Evidence.Joint,evidence,Set.forall_mem_image,mem_coe]

theorem common_iff {J : Finset (Transcript (User m))} (hh : 0 < h) :
    (Evidence.gather (evidence q h k J)).Derives i (h-1) ↔
      ∃ M : Profile m q, h ≤ M.keep i ∧ ∀ t ∈ J, (Evidence.byLog q h k t).Valid M :=
  (Evidence.common_iff hh i).trans joint_iff

def Shared (hh : 0 < h) (k B : Nat) (i : Slot q) (p : Transcript (User m) → Prop) :=
  ∀ J : Finset (Transcript (User m)), (∀ t ∈ J, Needed hh k i p t) →
    J.card = B * bits m q h → ∃ K ⊆ J, K.card = bits m q h ∧
      (Evidence.gather (evidence q h k K)).Derives i (h-1)

theorem shared_iff {p : Transcript (User m) → Prop} {B : Nat} :
    Shared hh k B i p ↔ Pack hh k 0 B i p := by
  constructor
  · intro share J test count
    obtain ⟨K,sub,size,yes⟩ := share J test count
    obtain ⟨M,high,good⟩ := (common_iff hh).mp yes
    let V := Evidence.trim h i M
    have deep : V.keep i = h := by simp [V,Evidence.trim,min_eq_right high]
    have cap : ∀ j, V.keep j ≤ h := Evidence.trim_bound h i M
    let c : Seed m q h := (V.initial,fun j ↦ ⟨V.keep j,Nat.lt_succ_of_le (cap j)⟩)
    refine ⟨c,K,sub,size.ge,fun t mem ↦ ⟨V,⟨(good t mem).trim i,deep,cap⟩,?_⟩⟩
    rw [RowBox.changes_eq,agrees_iff]
    exact ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
  intro pack J test count
  obtain ⟨c,L,sub,num,good⟩ := pack J test count
  obtain ⟨K,inc,size⟩ := exists_subset_card_eq num
  refine ⟨K,inc.trans sub,size,(common_iff hh).mpr
    ⟨Replay.Mixed.encode i c,(Replay.Mixed.deep i c).ge,fun t mem ↦ ?_⟩⟩
  exact (serves_zero (test t (sub (inc mem))).2.1).mp (good t (inc mem))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Density
