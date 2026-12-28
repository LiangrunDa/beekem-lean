module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofFree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound scanBound scan_poly)
open Neighborhood (Coord value)
open TracePlan (required Contains)
open BoundedProfile (restrict without)
open AncestorCheck (Token Candidate clash linked age)
open Levels.Retention (level)

variable {t : Transcript (User m)} {i j : Slot q} {c : Coord m q}
    {hh : 0 < h} {k d r l v : Nat} {M N : Profile m q} {B : Profile m q}
    {a : Address m q h} {x : User m} {s : View} {u : Option (Slot q)}

open Bands (Label Fixed threshold paths)
open Levels.Retention (Good)
open Replay.Nearby (Near)
variable {L : Label m q h r l} {w : Nat}

variable {f : Tokens m q l} {y z : Fin (l+1)}

open Finset
open Levels.Retention.Pairing (Matching Clear)
variable {J U : Finset (Fin (l+1))}

theorem ListExact.dual (yes : ListExact hh k i t L f) (run : Replay.RealLog q hh k t)
    (full : (Evidence.byLog q h k t).optimal.keep i = h) (le : w ≤ k) :
    ∃ J G, Free i t w L J ∧ Matching (arc t L) (active f w) G ∧
      J.card + G.card = (active f w).card ∧
      (∀ U, Free i t w L U → U.card ≤ J.card) ∧
      (∀ H, Matching (arc t L) (active f w) H → H.card ≤ G.card) ∧
      (active f w).card ≤ 2*J.card := by
  have trans : ∀ {x y z}, arc t L x y → arc t L y z → arc t L x z :=
    fun a b ↦ (no_chain run yes.1 a b).elim
  obtain ⟨J,sub,clear,G,valid,size⟩ := Retention.Pairing.dual (p := arc t L) (active f w) trans
  have sum := card_sdiff_add_card_eq_card sub
  refine ⟨J,G,(yes.free_iff run full le).mpr ⟨sub,clear⟩,valid,by omega,?_,?_,?_⟩
  · intro U good
    obtain ⟨inc,away⟩ := (yes.free_iff run full le).mp good
    have upper := valid.le_sdiff trans away
    have total := card_sdiff_add_card_eq_card inc
    omega
  · exact fun H ok ↦ (ok.le_sdiff trans clear).trans_eq size.symm
  have small := paired run yes.1 valid
  omega

theorem Free.many (free : Free i t w L J) :
    ∃ D : Finset (Profile m q), D.card = 2^J.card ∧
      (∀ M ∈ D, Good (Evidence.byLog q h w t) i M) ∧
      ∀ M ∈ D, ∀ N ∈ D, (∀ y ∈ J, On L M y ↔ On L N y) → M = N := by
  classical
  have realization (P : Finset (Fin (l+1))) :
      ∃ M, Good (Evidence.byLog q h w t) i M ∧ ∀ y ∈ J, On L M y ↔ y ∈ P := by
    obtain ⟨M,ok,use,skip⟩ := free (P ∩ J) inter_subset_right
    refine ⟨_,ok,fun y mem ↦ ⟨fun on ↦ ?_,fun hy ↦ use _ (mem_inter.mpr ⟨hy,mem⟩)⟩⟩
    exact Classical.byContradiction fun off ↦ skip _ (mem_sdiff.mpr ⟨mem,fun inP ↦ off (mem_inter.mp inP).1⟩) on
  choose F good same using realization
  have unique (P Q : Finset (Fin (l+1))) (p : P ⊆ J) (q : Q ⊆ J)
      (matchAll : ∀ y ∈ J, On L (F P) y ↔ On L (F Q) y) : P = Q := by
    ext y
    by_cases hy : y ∈ J
    · exact (same P y hy).symm.trans ((matchAll _ hy).trans (same Q y hy))
    exact iff_of_false (fun mem ↦ hy (p mem)) (fun mem ↦ hy (q mem))
  refine ⟨J.powerset.image F,?_,?_,?_⟩
  · rw [← card_powerset,card_image_iff]
    intro P p Q q eq
    exact unique _ _ (mem_powerset.mp p) (mem_powerset.mp q) (by rw [eq]; exact fun _ _ ↦ Iff.rfl)
  · intro M mem
    obtain ⟨P,_,rfl⟩ := mem_image.mp mem
    exact good P
  intro M mem N atN matchAll
  obtain ⟨P,p,rfl⟩ := mem_image.mp mem
  obtain ⟨Q,q,rfl⟩ := mem_image.mp atN
  exact congrArg F (unique P Q (mem_powerset.mp p) (mem_powerset.mp q) matchAll)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof
