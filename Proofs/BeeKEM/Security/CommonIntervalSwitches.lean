module

public import Proofs.BeeKEM.Security.CommonIntervalPreset

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open Neighborhood (Coord value)
open Lottery.Retry (wire)
open CoveringArray (Agrees)

variable {m q k d L : Nat} {t : Transcript (User m)} {use : Access m} {M : Mask m q}
  {s : Finset (Coord m q)} {w domain : Finset (Slot q)} {i : Slot q} {init : User m → Bool}

namespace Pins

def issued (q : Nat) (t : Transcript (User m)) : Finset (Slot q) :=
  Finset.univ.filter fun i ↦ i.val+1 ∈ Scan.updateIds t.log

theorem mem_issued : i ∈ issued q t ↔ IsUpdate t.log (i.val+1) := by
  simp only [issued, Finset.mem_filter, Finset.mem_univ, true_and, Scan.mem_updateIds]

theorem row_touched : Sum.inr i ∈ touched q t.log ↔ i ∈ issued q t := by
  rw [mem_issued]
  constructor
  · intro mem
    obtain ⟨r, seen, fromEntry⟩ := mem_touched.mp mem
    cases r with
    | create a e => cases e <;> simp [entry] at fromEntry
    | update a e =>
      cases e with
      | zero => contradiction
      | succ e =>
        rw [entry] at fromEntry
        split at fromEntry
        · obtain rfl := Sum.inr.inj (Option.some.inj fromEntry)
          exact ⟨a, seen⟩
        · contradiction
    | _ => simp [entry] at fromEntry
  · exact fun ⟨_, up⟩ ↦ row_mem up

theorem base_row (ok : ValidMask use k t M)
    (marked : ∀ a ∈ s, a ∈ touched q t.log → value M a = true)
    (yes : base use t s (.inr i) = true) : M.row i = true := by
  rcases base_iff.mp yes with low | ⟨a, ha, ne, dep⟩
  · exact (valid_iff_range.mp ok).1.2 i low
  · exact dep.forces ok.2.1 (marked a ha (dep.touched ne).1)

theorem frozen_eq (t : Transcript (User m)) (w : Finset (Slot q)) :
    frozenRows (w.image Sum.inr ∪ (touched q t.log)ᶜ) = issued q t \ w := by
  ext a
  simp only [frozen_iff, Finset.mem_union, Finset.mem_compl, row_touched, not_or,
    not_not, Finset.mem_sdiff, Finset.mem_image, Sum.inr.injEq, exists_eq_right]
  exact and_comm

end Pins

namespace Template

def switches (init : User m → Bool) (domain : Finset (Slot q)) : Lottery.Sharing.Layout m q :=
  ⟨Sum.elim init (fun _ ↦ false),
    Sum.elim (fun _ ↦ none) (fun j ↦ if j ∈ domain then some (.inr j) else none)⟩

variable {F : Fin L → Lottery.Sharing.Layout m q} {j : Fin L} (pos : 0 < L)

theorem switches_eq (entry : F j = switches init domain) (x : Fin (m+1+(q+1)) → Bool) :
    (layout F pos).build j x =
      ⟨init, fun a ↦ if a ∈ domain then x (wire m q (.inr a)) else false⟩ := by
  change Pins.mask ((F j).read (Lottery.Retry.read m q x)) = _
  rw [entry]
  apply congrArg₂ Mask.mk
  · rfl
  · funext a
    by_cases active : a ∈ domain <;>
      simp [switches, Lottery.Sharing.Layout.read, Lottery.Retry.read, active]

theorem switches_work (entry : F j = switches M.initial domain)
    (free : Pins.Independent use k t s) (ok : ValidMask use k t M)
    (marked : ∀ a ∈ s, a ∈ Pins.touched q t.log → value M a = true)
    (allowed : ∀ l, M.row l = true → l ∈ domain)
    (few : (Pins.frozenRows s ∩ domain).card ≤ d) : (layout F pos).Works k use t d j := by
  refine ⟨(Pins.frozenRows s ∩ domain).image (fun l ↦ wire m q (.inr l)),
    fun a ↦ Pins.base use t s ((wire m q).symm a), Finset.card_image_le.trans few, ?_⟩
  intro x agree
  rw [switches_eq pos entry]
  apply free.rows ok marked
  intro l mem
  by_cases active : l ∈ domain
  · have eq := agree _ (Finset.mem_image_of_mem (fun j ↦ wire m q (.inr j))
      (Finset.mem_inter.mpr ⟨mem, active⟩))
    simpa only [ite_eq_left active, Equiv.symm_apply_apply] using eq
  · rw [ite_eq_right active]
    exact (Bool.eq_false_iff.mpr fun yes ↦ active (allowed l (Pins.base_row ok marked yes))).symm

theorem switches_parallel (entry : F j = switches M.initial domain)
    (ok : ValidMask use k t M) (allowed : ∀ l, M.row l = true → l ∈ domain)
    (pair : Pins.Parallel t.dag w)
    (off : ∀ i ∈ w, (least q use t).row i = false)
    (on : ∀ i ∈ w, M.row i = true)
    (few : ((Pins.issued q t \ w) ∩ domain).card ≤ d) : (layout F pos).Works k use t d j := by
  have pass := clear_iff.mpr ⟨_, ok⟩
  have free := Pins.parallel_independent pair off
    (fun i mem ↦ (valid_iff_range.mp ok).2.2.2 i (on i mem))
  apply switches_work pos entry (free.with_unused pass) ok _ allowed
  · rw [Pins.frozen_eq]
    exact few
  · intro a mem active
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp
      ((Finset.mem_union.mp mem).resolve_right (fun out ↦ Finset.mem_compl.mp out active))
    exact on i hi

theorem switches_after (entry : F j = switches M.initial domain)
    (ok : ValidMask use k t M) (allowed : ∀ l, M.row l = true → l ∈ domain)
    (pair : Pins.Parallel t.dag w)
    (outside : ∀ i ∈ w, ∀ l : Slot q, Targets use t.log l → i.val+1 ∉ t.dag.atEvent (l.val+1))
    (on : ∀ i ∈ w, M.row i = true)
    (few : ((Pins.issued q t \ w) ∩ domain).card ≤ d) : (layout F pos).Works k use t d j := by
  apply switches_parallel pos entry ok allowed pair _ on few
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨l, hit, path⟩ := least_row.mp yes
  exact outside i hi l hit path.in_view

end Template
end Proofs.BeeKEM.Security.Live.Wide.Select.Common
