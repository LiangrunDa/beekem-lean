module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRunPack

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook

open Online.Adaptive.Ordinal (index index_eq Chart)

variable {W B : Finset Nat} {r d l k R : Nat}

variable {V D : User m → Finset Nat} {b : User m}

theorem single {a : Atom m q} (free : ∀ u ∈ W, ¬Atom.blocks a u)
    (mem : r ∈ inside W B) (bad : Atom.blocks a r) :
    prev W r = prev W a.2.2.2.1.val := by
  obtain ⟨_,pos,lt⟩ := mem_filter.mp mem
  have top := pos.trans lt
  have no := free _ (roof_mem top)
  rw [Atom.blocks,ite_eq_right pos.ne'] at bad
  rw [Atom.blocks,ite_eq_right top.ne'] at no
  rcases bad with tail|⟨lo,hi⟩
  · exact (no (.inl (tail.trans lt))).elim
  refine prev_same lo.le fun u hu low ↦ lt_of_not_ge fun high ↦ free u hu ?_
  rw [Atom.blocks,ite_eq_right (Nat.zero_le _ |>.trans_lt low).ne']
  exact .inr ⟨low,high.trans hi⟩

def label (V D : User m → Finset Nat) (a : Atom m q) : User m × Nat :=
  (a.1,if (gaps (V a.1) (D a.1)).Nonempty then prev (V a.1) a.2.2.2.1.val else 0)

variable {C : Word m q R}

theorem charged (ok : Separates C V D) (mem : l ∈ jobs (V b) (D b)) :
    ∃ j, label V D (C j) = (b,l) := by
  unfold jobs at mem
  split at mem
  · rename_i ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp mem
    obtain ⟨j,eq,bad⟩ := ok.2 b u (mem_filter.mp hu).1
    have one := single (a := C j) (fun v hv block ↦ ok.1 b v hv ⟨j,eq,block⟩) hu bad
    exact ⟨j,by rw [label,eq,ite_eq_left ne,one]⟩
  rename_i empty
  obtain ⟨u,hu,rfl⟩ := mem_image.mp mem
  obtain ⟨j,eq,_⟩ := ok.2 b u hu
  exact ⟨j,by rw [label,eq,ite_eq_right empty]⟩

theorem lower (ok : Separates C V D) : cost V D ≤ R := by
  have sub : keys V D ⊆ univ.image (fun j ↦ label V D (C j)) := by
    rintro ⟨b,l⟩ mem
    obtain ⟨j,eq⟩ := charged ok (mem_keys.mp mem)
    exact mem_image.mpr ⟨j,mem_univ _,eq⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem optimal (bound : ∀ b, roof (V b) ≤ q+1) :
    (∃ C : Word m q R, Separates C V D) ↔
      (∀ b, Disjoint (V b) (D b)) ∧ cost V D ≤ R := by
  refine ⟨fun ⟨_,ok⟩ ↦ ⟨?_,lower ok⟩,fun ⟨ok,le⟩ ↦ build bound ok le⟩
  exact fun b ↦ disjoint_left.mpr fun r yes no ↦ ok.1 b r yes (ok.2 b r no)

end RunBook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
