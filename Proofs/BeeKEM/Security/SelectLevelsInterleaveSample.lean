module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveSeed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Interleave

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Links TracePlan
open Lineage (altitude)
open Replay.Mixed (Seed encode)

variable {a b c : Address m q h} {hh : 0 < h} {k l : Nat} {i j : Slot q}
    {t : Transcript (User m)} {C D : Set (Evidence m q h)} {E : Evidence m q h}
    {M : Profile m q} {p : Names.Region m}

abbrev Record (m : Nat) := Nat × Transcript (User m)

def entry (q h : Nat) (w : Record m) := Evidence.byLog q h w.1 w.2

def Batch (h : Nat) (i : Slot q) (W : Finset (Record m)) :=
  ∃ c : Seed m q h, ∀ w ∈ W, (entry q h w).Valid (encode i c)

def Tests (h : Nat) (i : Slot q) (p : Names.Region m) (r : Nat) :=
  ∀ W : Finset (Record m), (∀ w ∈ W, p w.1 w.2) → W.card ≤ r → Batch h i W

theorem tests_iff {r : Nat} : Tests h i p r ↔ Checks (pool q h p) i r := by
  classical
  constructor
  · intro test W sub size
    have pick (e : ↥W) : ∃ w : Record m, p w.1 w.2 ∧ entry q h w = e.val := by
      obtain ⟨k,t,mem,eq⟩ := sub e.property
      exact ⟨(k,t),mem,eq⟩
    choose f mem eq using pick
    have card : (univ.image f).card ≤ r :=
      card_image_le.trans (by simpa only [card_univ,Fintype.card_coe] using size)
    obtain ⟨x,yes⟩ := test (univ.image f) (by
      intro w hw
      obtain ⟨e,_,rfl⟩ := mem_image.mp hw
      exact mem e) card
    refine ⟨_,(Replay.Mixed.deep i x).ge,?_⟩
    intro E hE
    let e : ↥W := ⟨E,hE⟩
    have hit := yes (f e) (mem_image_of_mem f (mem_univ e))
    rw [eq e] at hit
    exact hit
  intro check W all size
  have sub : (↑(W.image (entry q h)) : Set (Evidence m q h)) ⊆ pool q h p := by
    intro E hE
    obtain ⟨w,mem,rfl⟩ := mem_image.mp hE
    exact ⟨_,_,all w mem,rfl⟩
  obtain ⟨M,deep,yes⟩ := check _ sub (card_image_le.trans size)
  refine ⟨advice h M,fun w mem ↦ ?_⟩
  rw [encode_eq deep]
  exact (yes _ (mem_image_of_mem _ mem)).trim i

def amount (h : Nat) (i : Slot q) (A : Nat) := bound h i (Nat.clog 2 (A+2))

theorem by_adds (real : Names.Real hh i p) {A : Nat}
    (low : ∀ k t, p k t → Replay.Ranked.adds t (i.val+1) ≤ A) :
    Names.Joint h i p ↔ Tests h i p (amount h i A) :=
  joint_pool.trans ((shallow_iff hh (pool_good real) (pool_low real low)).trans tests_iff.symm)

theorem small_batches (real : Names.Real hh i p) :
    Names.Joint h i p ↔ Tests h i p (amount h i i.val) :=
  joint_pool.trans ((shallow_iff hh (pool_good real) (pool_depth real)).trans tests_iff.symm)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Interleave
