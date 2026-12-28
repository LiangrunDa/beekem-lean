module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorMain
public import Proofs.BeeKEM.Security.IntervalMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

namespace Mirror

open Neighborhood (Sub)
open Common (ValidMask)
open Learning (Replayed)

variable {X Y Z : Mask m q} {c : Book m q r} {l : Fin r}

variable {use : Common.Access m}

def Contiguous (M : Mask m q) : Prop :=
  ∀ i j, M.row i = true → M.row j = true → ∀ l, i ≤ l → l ≤ j → M.row l = true

theorem Contiguous.interval (u : Option (User m)) (lo hi : Wide.Slot q) :
    Contiguous (Wide.Select.Interval.mask u lo hi) := by
  simp only [Contiguous,Wide.Select.Interval.mask,decide_eq_true_eq]
  exact fun _ _ a b _ left right ↦ ⟨a.1.trans left,right.trans b.2⟩

theorem card_of_rank (eq : ∀ x i, i ∈ owned qs X x → ∀ j ∈ owned qs X x, i ≤ j →
    rank qs Y x i = rank qs Y x j) :
    (labels qs X Y).card = (people qs X).card := by
  rw [← owners (Y := Y),eq_comm,Finset.card_image_iff]
  rintro ⟨x,d⟩ hd ⟨y,e⟩ he same
  change x = y at same
  subst y
  rcases mem_classes.mp (mem_labels.mp hd) with ⟨i,hi,di⟩|⟨nil,_,zero⟩ <;>
    rcases mem_classes.mp (mem_labels.mp he) with ⟨j,hj,ej⟩|⟨nil',_,zero'⟩
  · have found := (le_total i j).elim (eq _ _ hi _ hj) (fun le ↦ (eq _ _ hj _ hi le).symm)
    exact Prod.ext rfl (di.symm.trans (found.trans ej))
  · exact False.elim ((Finset.ne_empty_of_mem hi) nil')
  · exact False.elim ((Finset.ne_empty_of_mem hj) nil)
  · exact Prod.ext rfl (zero.trans zero'.symm)

theorem positive_count (valid : ValidMask use k t X) (one : Contiguous X) :
    count q k use t true = (people t.log (Common.least q use t)).card := by
  have needs := (Common.valid_iff_range.mp valid).1
  have apart := wallet_iff.mp valid.2.2
  apply card_of_rank
  intro u i hi j hj le
  apply rank_eq le
  intro l hit a b
  have bit := one _ _ (needs.2 _ (mem_owned.mp hi).1) (needs.2 _ (mem_owned.mp hj).1) _ a.le b
  have flipBit := apart.2 l bit
  simp only [flip,(mem_owned.mp hit).1,Bool.not_true,Bool.false_eq_true] at flipBit

theorem participant (log : EntryLog t.dag t.log)
    (hit : x ∈ people t.log (Common.least q use t)) :
    Query.create x 0 ∈ t.log ∨ ∃ a d, Query.add a x d ∈ t.log := by
  suffices ∃ v, Entered t.log v x by
    obtain ⟨v,entered⟩ := this
    rcases entered with start|⟨d,_,u,admitted⟩
    · exact .inl start
    · exact .inr ⟨u,d,admitted⟩
  rcases mem_people.mp hit with init|⟨i,row⟩
  · obtain ⟨_,_,_,_,⟨u,_,_,entered,_⟩,_⟩ := Common.least_initial.mp init
    exact ⟨_,entered⟩
  · exact ⟨_,log.entered _ (Nat.succ_pos _) x (mem_owned.mp row).2⟩

theorem target_owner (challenge : Common.Targets use t.log i)
    (up : Query.update x (i.val+1) ∈ t.log) :
    x ∈ people t.log (Common.least q use t) :=
  mem_people.mpr (.inr ⟨i,mem_owned.mpr ⟨Common.least_target challenge,up⟩⟩)

theorem no_leak (none : ∀ x s, Query.compromise x s ∉ t.log) :
    count q k use t false = 0 ∧ Common.clear q use k t = true := by
  have noRows (u : User m) : owned t.log (retained q k t.log) u = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hit
    obtain ⟨x,_,v,leak,_⟩ := retained_row.mp (mem_owned.mp hit).1
    exact none _ _ leak
  refine ⟨?_,Scan.outsideWallet_iff.mpr (fun u v h ↦ (none u v h).elim)⟩
  rw [count,ite_eq_right Bool.false_ne_true,Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨x,d⟩ hit
  rcases mem_classes.mp (mem_labels.mp hit) with ⟨i,inside,_⟩ | ⟨_,active,_⟩
  · exact (Finset.ne_empty_of_mem inside) (noRows _)
  · obtain ⟨v,leak,_⟩ := retained_initial.mp active
    exact none _ _ leak

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
