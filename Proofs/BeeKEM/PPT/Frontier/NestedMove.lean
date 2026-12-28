module

public import Proofs.BeeKEM.PPT.Frontier.NestedMoveBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Levels.Survives
open Phase.Traffic.Bands
open Phase.Traffic.ScanRows.Intervals (same_retention same_labels)

variable {M Q k e d : Nat} {t y v : Transcript (User M)}

theorem empty_good (no : ∀ i : Wide.Slot Q, ¬ Common.Targets (Common.all M) y.log i) :
    Good Q k e d y := by
  have none := not_exists.mpr no
  refine .inl ⟨Common.clear_of_empty none, min_le_of_left_le ?_⟩
  have zero : Mirror.count Q k (Common.all M) y true = 0 := by
    simp [Mirror.count, Common.least_of_empty none, Mirror.labels, Mirror.classes, Mirror.owned]
    ext
    simp
  exact zero.le.trans (Nat.zero_le _)

private theorem same_least (dg : y.dag = v.dag)
    (left : List.Forall₂ Phase.Weakens t.log v.log)
    (right : List.Forall₂ Phase.Weakens t.log y.log)
    (targets : ∀ i : Wide.Slot Q,
      Common.Targets (Common.all M) v.log i ↔ Common.Targets (Common.all M) y.log i) :
    Common.least Q (Common.all M) v = Common.least Q (Common.all M) y := by
  have same (R : Mask M Q) : R.Rostered v.dag v.log ↔ R.Rostered y.dag y.log := by
    rw [dg, ← Phase.rostered_iff left, ← Phase.rostered_iff right]
  have a := Common.least_minimal (t := v) (use := Common.all M)
    ((same _).mpr (Common.least_rostered Q (Common.all M) y))
    (fun j hit ↦ Common.least_target ((targets j).mp hit))
  have b := Common.least_minimal (t := y) (use := Common.all M)
    ((same _).mp (Common.least_rostered Q (Common.all M) v))
    (fun j hit ↦ Common.least_target ((targets j).mpr hit))
  exact congrArg₂ Mask.mk (funext fun x ↦ Bool.eq_iff_iff.mpr ⟨a.1 x,b.1 x⟩)
    (funext fun j ↦ Bool.eq_iff_iff.mpr ⟨a.2 j,b.2 j⟩)

private theorem same_permitted (weak : List.Forall₂ Phase.Weakens t.log y.log)
    (c : Neighborhood.Coord M Q) :
    Pack.Labeling.permitted k t c = Pack.Labeling.permitted k y c := by
  cases c <;> simp only [Pack.Labeling.permitted, Scan.lastAdd, Scan.later, Scan.issuedAfter,
    Scan.personalEvents, Scan.added, Phase.leaks weak, Phase.updates weak, Phase.joins weak] <;> rfl

private theorem same_good (left : List.Forall₂ Phase.Weakens t.log v.log)
    (right : List.Forall₂ Phase.Weakens t.log y.log)
    (least : Common.least Q (Common.all M) v = Common.least Q (Common.all M) y) :
    Good Q k e d v ↔ Good Q k e d y := by
  have clear : Common.clear Q (Common.all M) k v = Common.clear Q (Common.all M) k y := by
    rw [Common.clear, Common.clear, least, ← Phase.outsideWallet left, Phase.outsideWallet right]
  have minimum : Mirror.minimum Q k (Common.all M) v = Mirror.minimum Q k (Common.all M) y := by
    unfold Mirror.minimum Mirror.count
    rw [least, ← same_retention left, same_retention right]
    simp only [← same_labels left, same_labels right]
  have forced : FairRows.forced Q k v = FairRows.forced Q k y := by
    simp only [FairRows.forced, least, ← same_permitted left, same_permitted right]
  rw [Good, Good, Mirror.Test, Mirror.Test, FairRows.Fits, FairRows.Fits, clear, minimum, forced]

theorem Each.move (yes : Each Q k e d t) (dg : y.dag = t.dag)
    (weak : List.Forall₂ Phase.Weakens t.log y.log) (one : challengeCount y.log ≤ 1) :
    Good Q k e d y := by
  by_cases has : ∃ i : Wide.Slot Q, Common.Targets (Common.all M) y.log i
  · obtain ⟨i,hit⟩ := has
    have focus := Focus.maps i t
    refine (same_good focus weak (same_least (v := Focus.atSlot i t) dg focus weak ?_)).mp (yes i)
    intro j
    obtain ⟨a,c,_,ask⟩ := hit.1
    constructor
    · rintro ⟨⟨_,_,_,seen⟩,_⟩
      have eq : j = i := Fin.ext (Nat.succ.inj (Focus.ask.mp seen).1)
      exact eq.symm ▸ hit
    · rintro ⟨⟨x,b,on,seen⟩,up⟩
      have eq := (Query.challenge.inj (Phase.unique_challenge one seen ask)).2.2
      exact ⟨⟨x,b,on,Focus.ask.mpr ⟨eq,(Phase.changes weak).original seen⟩⟩,
        (Phase.changes focus).identity.mpr ((Phase.changes weak).identity.mp up)⟩
  exact empty_good (not_exists.mp has)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces
