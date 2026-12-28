module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsPages
public import Proofs.BeeKEM.Security.CommonIntervalRange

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

open Learning (Replayed)

def tag (x : User m) : Fin (m+2) := x.succ

def sender (i : Wide.Slot q) : Option (Query (User m)) → Fin (m+2)
  | some (.update x e) => if e = i.val+1 then tag x else 0
  | _ => 0

def feature (m q : Nat) : Feature m q (m+2) :=
  ⟨fun i xs ↦ sender i xs.getLast?⟩

theorem sender_iff {z : Option (Query (User m))} :
    sender i z = tag x ↔ z = some (.update x (i.val+1)) := by
  have ne : (0 : Fin (m+2)) ≠ tag x := by exact (Fin.succ_ne_zero x).symm
  cases z with
  | none => simp [sender,ne]
  | some y =>
    cases y <;> simp [sender,ne]
    split
    · simp_all [tag]
    · simp_all

theorem feature_iff (actual : Serial 1 qs) :
    (feature m q).get i (throughRow i qs) = tag x ↔ Query.update x (i.val+1) ∈ qs :=
  sender_iff.trans (actual.last_update x)

variable {M : Mask m q} {z : Parts m r}

def kept (b : Book m q r) (x : User m) : Bool :=
  (List.finRange r).all fun l ↦ decide ((b l).1.1 = x → (b l).1.2 = 0)

def good (b : Book m q r) (i : Wide.Slot q) (a : Fin (m+2)) : Bool :=
  (List.finRange r).all fun l ↦ decide (a = tag (b l).1.1 →
    (b l).2.1.val ≤ i.val+1 → i.val+1 ≤ (b l).2.2.val → False)

def raw (m q r : Nat) : Online m q (width m q r) :=
  Feature.encode (m+2) (fun a ↦ kept (lookup a)) (fun a ↦ good (lookup a))

def table (m q r : Nat) : Online m q (width m q r) :=
  Guard.program (raw m q r) (feature m q)

def plain (t : Transcript (User m)) (b : Book m q r) : Mask m q :=
  (((raw m q r).planWith (feature m q).cut).selected (encode b) t)

theorem plain_initial (b : Book m q r) :
    (plain t b).initial x = true ↔ ∀ l, (b l).1.1 = x → (b l).1.2 = 0 := by
  change kept (lookup (encode b)) x = true ↔ _
  simp only [lookup_encode,kept,List.all_eq_true,List.mem_finRange,forall_true_left,
    decide_eq_true_eq]

theorem plain_row (b : Book m q r) (actual : Serial 1 t.log) :
    (plain t b).row i = true ↔ ∀ l, Query.update (b l).1.1 (i.val+1) ∈ t.log →
      (b l).2.1.val ≤ i.val+1 → i.val+1 ≤ (b l).2.2.val → False := by
  change (raw m q r).read (encode b) i (Feature.key m
    ((feature m q).get i (throughRow i t.log))) = true ↔ _
  rw [raw,Feature.encode_row,lookup_encode]
  simp only [good,List.all_eq_true,List.mem_finRange,forall_true_left,decide_eq_true_eq,
    feature_iff actual]

theorem Sound.wallet (ok : Sound k t.log M z) (actual : Serial 1 t.log) :
    (plain t (compress q k t.log z)).OutsideWallet t.log k := by
  intro u v leak
  constructor
  · intro mark
    obtain ⟨l,rfl,hit⟩ := ok.cover _ _ leak
    exact flag_iff.mp ((plain_initial _).mp mark l rfl) v hit
  · intro i mark mem up
    by_contra! few
    obtain ⟨l,eq,lo,hi⟩ := ok.covered (i := i) leak up mem few
    exact (plain_row _ actual).mp mark l (eq.symm ▸ up) lo hi

theorem Sound.contains (ok : Sound k t.log M z) (actual : Serial 1 t.log)
    (wallet : M.OutsideWallet t.log k) :
    Neighborhood.Sub M (plain t (compress q k t.log z)) := by
  constructor
  · intro u needed
    apply (plain_initial _).mpr
    intro l eq
    change (z l).1 = u at eq
    subst u
    exact flag_iff.mpr fun v hit ↦ (wallet _ _ (ok.real l v hit)).1 needed
  · intro i needed
    exact (plain_row _ actual).mpr (ok.spared wallet needed)

def picked (k q : Nat) (t : Transcript (User m)) (z : Parts m r) :=
  ((table m q r).planWith throughRow).selected (encode (compress q k t.log z)) t

theorem Sound.selected (ok : Sound k t.log M z) (actual : Replayed t)
    (closed : M.Rostered t.dag t.log) (wallet : M.OutsideWallet t.log k) :
    Neighborhood.Sub M (picked k q t z) ∧ (picked k q t z).Rostered t.dag t.log ∧
    (picked k q t z).OutsideWallet t.log k :=
  ⟨Guard.maximal _ _ _ t actual closed (ok.contains actual.serial wallet),
    Guard.rostered _ _ _ t actual,Guard.inherits _ _ _ t actual (ok.wallet actual.serial)⟩

theorem Enough.valid {use : Common.Access m}
    (enough : Enough r k t.log (Common.least q use t)) (actual : Replayed t)
    (ready : Common.clear q use k t = true) :
    ∃ a, Common.ValidMask use k t (((table m q r).planWith throughRow).selected a t) := by
  obtain ⟨z,ok⟩ := enough
  obtain ⟨cover,closed,wallet⟩ := ok.selected actual (Common.least_rostered q use t)
    (Scan.outsideWallet_iff.mp ready)
  exact ⟨encode (compress q k t.log z),fun _ hit ↦ cover.2 _ (Common.least_target hit),closed,wallet⟩

theorem Grouped.maximal (h : Grouped r q k t.log) (log : EntryLog t.dag t.log) (actual : Replayed t) :
    ∃ a, ((table m q r).planWith throughRow).selected a t = Common.greatest q k t := by
  obtain ⟨z,ok⟩ := h.enough log (Common.greatest q k t)
  obtain ⟨le,closed,wallet⟩ := ok.selected actual (Common.greatest_rostered q k t)
    (Common.greatest_wallet q k t)
  have ge := (Common.sub_greatest_iff closed).mpr wallet
  refine ⟨encode (compress q k t.log z),?_⟩
  change picked k q t z = Common.greatest q k t
  have a := funext fun x ↦ Bool.eq_iff_iff.mpr (Iff.intro (ge.1 x) (le.1 x))
  have b := funext fun i ↦ Bool.eq_iff_iff.mpr (Iff.intro (ge.2 i) (le.2 i))
  exact congrArg₂ Mask.mk a b

theorem Grouped.valid {use : Common.Access m} (h : Grouped r q k t.log)
    (log : EntryLog t.dag t.log) (actual : Replayed t) (ready : Common.clear q use k t = true) :
    ∃ a, Common.ValidMask use k t (((table m q r).planWith throughRow).selected a t) := by
  obtain ⟨a,eq⟩ := h.maximal log actual
  exact ⟨a,eq.symm ▸ Common.clear_iff_greatest.mp ready⟩

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
