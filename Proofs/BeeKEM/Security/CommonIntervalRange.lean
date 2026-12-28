module

public import Proofs.BeeKEM.Security.CommonIntervalLeast
public import Proofs.BeeKEM.Security.NeighborhoodLargest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open Neighborhood (Sub)

variable {m q k : Nat} {t : Transcript (User m)} {use use' : Access m}
  {x : User m} {i j : Slot q} {M : Mask m q}

def greatest (q k : Nat) (t : Transcript (User m)) : Mask m q where
  initial b := (Scan.leaks t.log).all fun z ↦
    decide (z.1 = b → k ≤ Scan.later t.log z.2 b (Scan.lastAdd t.log z.2 b))
  row := Scan.walletClear t.dag t.log k

theorem greatest_initial : (greatest q k t).initial x = true ↔
    ∀ v, Query.compromise x v ∈ t.log → k ≤ Scan.later t.log v x (Scan.lastAdd t.log v x) := by
  simp only [greatest, List.all_eq_true, Prod.forall, Scan.mem_leaks, decide_eq_true_eq]
  exact ⟨fun h v leak ↦ h x v leak rfl, by rintro h _ v leak rfl; exact h v leak⟩

theorem greatest_row : (greatest q k t).row j = true ↔
    (rosterLeast t.dag t.log j).OutsideWallet t.log k := Scan.outsideWallet_iff

theorem greatest_rostered (q k : Nat) (t : Transcript (User m)) :
    (greatest q k t).Rostered t.dag t.log := by
  intro a mark
  have ok := greatest_row.mp mark
  have closed := rosterLeast_rostered t.dag t.log a
  obtain ⟨init, rows⟩ := closed a (rosterLeast_active _ _ _)
  exact ⟨fun b need ↦ greatest_initial.mpr fun v leak ↦ (ok b v leak).1 (init _ need),
    fun l edge ↦ greatest_row.mpr (rosterLeast_wallet closed (rows l edge) ok)⟩

theorem greatest_wallet (q k : Nat) (t : Transcript (User m)) :
    (greatest q k t).OutsideWallet t.log k :=
  fun b v leak ↦ ⟨fun init ↦ greatest_initial.mp init _ leak, fun l row ↦
    (greatest_row.mp row b v leak).2 l (rosterLeast_active _ _ _)⟩

theorem sub_greatest_iff (ok : M.Rostered t.dag t.log) :
    Sub M (greatest q k t) ↔ M.OutsideWallet t.log k := by
  refine ⟨fun sub ↦ (greatest_wallet _ _ _).down sub.1 sub.2, ?_⟩
  intro wallet
  exact ⟨fun b init ↦ greatest_initial.mpr fun v leak ↦ (wallet b v leak).1 init,
    fun _ row ↦ greatest_row.mpr (rosterLeast_wallet ok row wallet)⟩

theorem valid_iff_range :
    ValidMask use k t M ↔
      Sub (least q use t) M ∧ M.Rostered t.dag t.log ∧ Sub M (greatest q k t) := by
  constructor
  · rintro ⟨targets, closed, wallet⟩
    exact ⟨least_minimal closed targets, closed, (sub_greatest_iff closed).mpr wallet⟩
  · rintro ⟨lower, closed, upper⟩
    exact ⟨fun l hit ↦ lower.2 l (least_target hit), closed,
      (sub_greatest_iff closed).mp upper⟩

theorem clear_iff_range :
    clear q use k t = true ↔ Sub (least q use t) (greatest q k t) := by
  rw [clear, Scan.outsideWallet_iff, sub_greatest_iff (least_rostered _ _ _)]

theorem clear_iff_greatest :
    clear q use k t = true ↔ ValidMask use k t (greatest q k t) :=
  ⟨fun ok ↦ ⟨clear_iff_each.mp ok, greatest_rostered _ _ _, greatest_wallet _ _ _⟩,
    fun ok ↦ clear_iff.mpr ⟨_, ok⟩⟩

theorem least_mono (sub : ∀ i : Slot q, Targets use t.log i → Targets use' t.log i) :
    Sub (least q use t) (least q use' t) :=
  least_minimal (least_rostered _ _ _) fun i hit ↦ least_target (sub i hit)

theorem clear_mono (sub : ∀ i : Slot q, Targets use t.log i → Targets use' t.log i)
    (ok : clear q use' k t = true) : clear q use k t = true :=
  clear_iff_each.mpr fun i hit ↦ clear_iff_each.mp ok i (sub i hit)

theorem clear_sub (sub : ∀ a c, use a c = true → use' a c = true)
    (ok : clear q use' k t = true) : clear q use k t = true := by
  apply clear_mono _ ok
  rintro _ ⟨⟨a, c, yes, ask⟩, up⟩
  exact ⟨⟨a, c, sub _ _ yes, ask⟩, up⟩

theorem targets_or :
    Targets (fun a c ↦ use a c || use' a c) t.log i ↔
      Targets use t.log i ∨ Targets use' t.log i := by
  simp only [Targets, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨a, c, left | right, ask⟩, up⟩
    · exact .inl ⟨⟨a, c, left, ask⟩, up⟩
    · exact .inr ⟨⟨a, c, right, ask⟩, up⟩
  · rintro (⟨⟨a, c, left, ask⟩, up⟩ | ⟨⟨a, c, right, ask⟩, up⟩)
    · exact ⟨⟨a, c, .inl left, ask⟩, up⟩
    · exact ⟨⟨a, c, .inr right, ask⟩, up⟩

theorem clear_or :
    clear q (fun a c ↦ use a c || use' a c) k t = true ↔
      clear q use k t = true ∧ clear q use' k t = true := by
  refine ⟨fun ok ↦ ⟨clear_mono (fun _ h ↦ targets_or.mpr (.inl h)) ok,
    clear_mono (fun _ h ↦ targets_or.mpr (.inr h)) ok⟩, ?_⟩
  rintro ⟨left, right⟩
  exact clear_iff_each.mpr fun j hit ↦ (targets_or.mp hit).elim
    (clear_iff_each.mp left j) (clear_iff_each.mp right j)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common
