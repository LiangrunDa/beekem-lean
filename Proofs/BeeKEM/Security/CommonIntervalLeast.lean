module

public import Proofs.BeeKEM.Security.CommonMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

variable {m q k : Nat} {t : Transcript (User m)} {use : Access m}
  {x : User m} {i j : Slot q} {M : Mask m q}

def liveRows (q : Nat) (use : Access m) (t : Transcript (User m)) : Finset (Slot q) :=
  (Finset.univ.filter fun i : Slot q ↦ target use t.log i).biUnion fun i ↦
    (rosterDescent t.dag t.log).reached i i.val

theorem mem_liveRows : j ∈ liveRows q use t ↔
    ∃ i : Slot q, Targets use t.log i ∧ RosterDepends t.dag t.log i j := by
  simp only [liveRows, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    target_iff, roster_reached]

def least (q : Nat) (use : Access m) (t : Transcript (User m)) : Mask m q :=
  let rows := liveRows q use t
  { initial := fun b ↦ decide (∃ j ∈ rows, Scan.rosterLeaf t.dag t.log j b = true)
    row := fun j ↦ decide (j ∈ rows) }

theorem least_initial : (least q use t).initial x = true ↔
    ∃ i : Slot q, Targets use t.log i ∧ RosterNeeds t.dag t.log i x := by
  simp only [least, decide_eq_true_eq, mem_liveRows, Scan.rosterLeaf_iff]
  constructor
  · rintro ⟨a, ⟨b, target, path⟩, leaf⟩
    exact ⟨b, target, a, path, leaf⟩
  · rintro ⟨b, target, a, path, leaf⟩
    exact ⟨a, ⟨b, target, path⟩, leaf⟩

theorem least_row : (least q use t).row j = true ↔
    ∃ i : Slot q, Targets use t.log i ∧ RosterDepends t.dag t.log i j := by
  simp only [least, decide_eq_true_eq, mem_liveRows]

theorem least_target (hit : Targets use t.log i) : (least q use t).row i = true :=
  least_row.mpr ⟨i, hit, .refl⟩

theorem least_rostered (q : Nat) (use : Access m) (t : Transcript (User m)) :
    (least q use t).Rostered t.dag t.log := by
  intro l selected
  obtain ⟨a, hit, path⟩ := least_row.mp selected
  exact ⟨fun _ need ↦ least_initial.mpr ⟨a, hit, l, path, need⟩,
    fun _ edge ↦ least_row.mpr ⟨a, hit, path.tail edge⟩⟩

theorem least_minimal (ok : M.Rostered t.dag t.log)
    (active : ∀ i, Targets use t.log i → M.row i = true) :
    (∀ x, (least q use t).initial x = true → M.initial x = true) ∧
    (∀ j, (least q use t).row j = true → M.row j = true) := by
  constructor
  · intro b marked
    obtain ⟨a, hit, need⟩ := least_initial.mp marked
    exact ok.initial (active a hit) need
  · intro l marked
    obtain ⟨a, hit, path⟩ := least_row.mp marked
    exact ok.row (active a hit) path

theorem ValidMask.least_valid (ok : ValidMask use k t M) :
    ValidMask use k t (least q use t) := by
  obtain ⟨init, rows⟩ := least_minimal ok.2.1 ok.1
  exact ⟨fun _ ↦ least_target, least_rostered _ _ _, ok.2.2.down init rows⟩

theorem exists_valid_iff_least : (∃ R : Mask m q, ValidMask use k t R) ↔
    ValidMask use k t (least q use t) :=
  ⟨fun ⟨_, ok⟩ ↦ ok.least_valid, fun ok ↦ ⟨_, ok⟩⟩

theorem least_valid_iff_wallet :
    ValidMask use k t (least q use t) ↔ (least q use t).OutsideWallet t.log k :=
  ⟨fun h ↦ h.2.2, fun wallet ↦ ⟨fun _ ↦ least_target, least_rostered _ _ _, wallet⟩⟩

theorem least_wallet_iff :
    (least q use t).OutsideWallet t.log k ↔
      ∀ i : Slot q, Targets use t.log i → (rosterLeast t.dag t.log i).OutsideWallet t.log k := by
  constructor
  · exact fun ok _ hit ↦ rosterLeast_wallet (least_rostered _ _ _) (least_target hit) ok
  · intro every b v leak
    constructor
    · intro marked
      obtain ⟨a, hit, need⟩ := least_initial.mp marked
      exact (every a hit b v leak).1 (rosterLeast_initial.mpr need)
    · intro l marked
      obtain ⟨a, hit, path⟩ := least_row.mp marked
      exact (every a hit b v leak).2 l (rosterLeast_row.mpr path)

def clear (q : Nat) (use : Access m) (k : Nat) (t : Transcript (User m)) : Bool :=
  Scan.outsideWallet (least q use t) t.log k

theorem clear_iff : clear q use k t = true ↔ ∃ R : Mask m q, ValidMask use k t R := by
  rw [clear, Scan.outsideWallet_iff, exists_valid_iff_least, least_valid_iff_wallet]

theorem clear_iff_each : clear q use k t = true ↔
    ∀ i : Slot q, Targets use t.log i → Scan.walletClear t.dag t.log k i = true := by
  simp only [clear, Scan.outsideWallet_iff, least_wallet_iff, Scan.walletClear]

theorem clear_eq_fits (q : Nat) (use : Access m) (k : Nat) (t : Transcript (User m)) :
    clear q use k t = fits use k t (least q use t) := by
  rw [Bool.eq_iff_iff, clear_iff, fits_iff, exists_valid_iff_least]

theorem clear_of_chosen {L : Nat} {C : Menu m q L} (ok : C.chosen k use t = true) :
    clear q use k t = true := by
  obtain ⟨j, valid⟩ := (C.chosen_iff _ _ _).mp ok
  exact clear_iff.mpr ⟨_, valid⟩

theorem clear_of_empty (miss : ¬ ∃ i : Slot q, Targets use t.log i) :
    clear q use k t = true :=
  clear_iff_each.mpr fun a hit ↦ (miss ⟨a, hit⟩).elim

private theorem masks_same {R T : Mask m q}
    (init : ∀ b, R.initial b = true ↔ T.initial b = true)
    (rows : ∀ l, R.row l = true ↔ T.row l = true) : R = T := by
  have init_eq : R.initial = T.initial := funext fun b ↦ Bool.eq_iff_iff.mpr (init b)
  have rows_eq : R.row = T.row := funext fun l ↦ Bool.eq_iff_iff.mpr (rows l)
  cases R
  cases T
  exact congrArg₂ Mask.mk init_eq rows_eq

theorem least_of_empty (miss : ¬ ∃ i : Slot q, Targets use t.log i) :
    least q use t = ⟨fun _ ↦ false, fun _ ↦ false⟩ := by
  apply masks_same
  · intro b
    rw [least_initial]
    exact ⟨fun ⟨a, hit, _⟩ ↦ (miss ⟨a, hit⟩).elim, fun h ↦ nomatch h⟩
  · intro j
    rw [least_row]
    exact ⟨fun ⟨a, hit, _⟩ ↦ (miss ⟨a, hit⟩).elim, fun h ↦ nomatch h⟩

theorem least_all (q : Nat) (t : Transcript (User m)) :
    least q (all m) t = combined q t.dag t.log := by
  apply masks_same
  · intro b
    simp only [least_initial, combined_initial, all_iff]
  · intro l
    simp only [least_row, combined_row, all_iff]

theorem lottery_clear_iff : Lottery.clear q k t = true ↔
    (Game.Accept k true t → clear q (all m) k t = true) := by
  rw [Lottery.clear_iff_combined, clear, least_all, Scan.outsideWallet_iff]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common
